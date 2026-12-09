-- lilproof: checked with Lean 4.36.0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
namespace LilProof

theorem «lilproof'mul_self_nonneg» (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
grind_pattern «lilproof'mul_self_nonneg» => a * a
theorem «lilproof'mul_nonneg» (a b : Int) : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := Int.mul_nonneg
grind_pattern «lilproof'mul_nonneg» => a * b
theorem «lilproof'mul_nonpos» (a b : Int) : 0 ≤ a → b ≤ 0 → a * b ≤ 0 :=
  Int.mul_nonpos_of_nonneg_of_nonpos
grind_pattern «lilproof'mul_nonpos» => a * b
theorem «lilproof'pow_two» (a : Int) : a ^ 2 = a * a := by simp [Int.pow_succ, Int.pow_zero]
grind_pattern «lilproof'pow_two» => a ^ 2
theorem «lilproof'ediv_add_emod» (a b : Int) : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
grind_pattern «lilproof'ediv_add_emod» => a / b
grind_pattern «lilproof'ediv_add_emod» => a % b
theorem «lilproof'emod_nonneg» (a b : Int) : b ≠ 0 → 0 ≤ a % b := Int.emod_nonneg a
grind_pattern «lilproof'emod_nonneg» => a % b
theorem «lilproof'emod_lt» (a b : Int) : b ≠ 0 → a % b < b.natAbs := fun h => Int.emod_lt a h
grind_pattern «lilproof'emod_lt» => a % b
theorem «lilproof'ediv_le_self» (a b : Int) : 0 ≤ a → a / b ≤ a := Int.ediv_le_self b
grind_pattern «lilproof'ediv_le_self» => a / b
theorem «lilproof'ediv_nonneg» (a b : Int) : 0 ≤ a → 0 ≤ b → 0 ≤ a / b := Int.ediv_nonneg
grind_pattern «lilproof'ediv_nonneg» => a / b
-- An `int | None` used as an int is `x.getD 0`, once `ok` has ruled out None.
theorem «lilproof'some_getD» (x : Option Int) : x ≠ none → some (x.getD 0) = x := by
  cases x <;> simp
grind_pattern «lilproof'some_getD» => x.getD 0

-- Python's list indexing and slicing (negative indices count from the end;
-- slice bounds clamp) and `range`.
def «lilproof'index» {α : Type} (xs : List α) (i : Int) : Nat :=
  (if i < 0 then i + Int.ofNat xs.length else i).toNat
def «lilproof'get» {α : Type} [Inhabited α] (xs : List α) (i : Int) : α :=
  xs.getD («lilproof'index» xs i) default
def «lilproof'clamp» {α : Type} (xs : List α) (i : Int) : Nat :=
  (max 0 (min (Int.ofNat xs.length) (if i < 0 then i + Int.ofNat xs.length else i))).toNat
def «lilproof'slice» {α : Type} (xs : List α) (a b : Int) : List α :=
  (xs.take («lilproof'clamp» xs b)).drop («lilproof'clamp» xs a)
def «lilproof'drop» {α : Type} (xs : List α) (a : Int) : List α :=
  xs.drop («lilproof'clamp» xs a)
def «lilproof'range» (a b : Int) : List Int :=
  (List.range (b - a).toNat).map (fun i => a + Int.ofNat i)

@[ext, grind ext] structure «Order» where
  «quantity» : Int
  «unit_price» : Int
  «coupon» : Option Int
deriving DecidableEq, Inhabited

def «is_sane» («o» : «Order») : Bool :=
  (decide (((«Order».«quantity» «o») ≥ (0 : Int)) ∧ ((«Order».«unit_price» «o») ≥ (0 : Int))))

@[ext, grind ext] structure «Line» where
  «order» : «Order»
  «total» : Int
deriving DecidableEq, Inhabited

def «price» («o» : «Order») : «Line» :=
  (let «total'1» := ((«Order».«quantity» «o») * («Order».«unit_price» «o»)); (let «if'2» : Bool := decide ((«Order».«coupon» «o») ≠ (none : Option Int)); let «total'4» := (if («if'2» = true) then (let «total'3» := (Max.max (0 : Int) («total'1» - (Max.max (0 : Int) (Option.getD («Order».«coupon» «o») 0)))); «total'3») else «total'1»); («Line».mk «o» «total'4»)))

def «price'ok» («o» : «Order») : Bool :=
  (let «total'1» := ((«Order».«quantity» «o») * («Order».«unit_price» «o»)); (let «if'2» : Bool := decide ((«Order».«coupon» «o») ≠ (none : Option Int)); ((if («if'2» = true) then (decide ((«Order».«coupon» «o») ≠ none) && (let «total'3» := (Max.max (0 : Int) («total'1» - (Max.max (0 : Int) (Option.getD («Order».«coupon» «o») 0)))); true)) else true) && (let «total'5» := (if («if'2» = true) then (let «total'4» := (Max.max (0 : Int) («total'1» - (Max.max (0 : Int) (Option.getD («Order».«coupon» «o») 0)))); «total'4») else «total'1»); true))))

def «total_due» («orders» : List «Order») : Int :=
  (List.sum (List.map (fun «o'1» => («Line».«total» («price» «o'1»))) «orders»))

def «total_due'ok» («orders» : List «Order») : Bool :=
  (decide ((List.all «orders» (fun «o'2» => decide ((«price'ok» «o'2») = true))) = true))

theorem «sane_orders_never_owe_negative» : ∀ («orders» : List «Order»), (((decide ((«total_due'ok» «orders») = true))) = true ∧ (((List.all «orders» (fun «o'1» => decide ((«is_sane» «o'1») = true))) = true) → ((«total_due» «orders») ≥ (0 : Int)))) := by
  intro «orders»
  first | grind [«is_sane», «price», «price'ok», «total_due», «total_due'ok»] | (induction «orders» <;> grind [«is_sane», «price», «price'ok», «total_due», «total_due'ok»])

end LilProof

#print axioms LilProof.«sane_orders_never_owe_negative»
