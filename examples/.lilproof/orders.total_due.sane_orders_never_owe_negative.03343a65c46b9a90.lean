-- lilproof: checked with Lean 4.36.0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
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
-- Dividing by the same positive number keeps order (`x // w <= y // w`).
theorem «lilproof'ediv_mono» (a c b : Int) : 0 < b → a ≤ c → a / b ≤ c / b :=
  Int.ediv_le_ediv
grind_pattern «lilproof'ediv_mono» => a / b, c / b
theorem «lilproof'fdiv_mono» (a c b : Int) : 0 < b → a ≤ c → Int.fdiv a b ≤ Int.fdiv c b := by
  intro hb h
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hb), Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hb)]
  exact Int.ediv_le_ediv hb h
grind_pattern «lilproof'fdiv_mono» => Int.fdiv a b, Int.fdiv c b
-- `min(xs)` and `max(xs)` bound every element (`getD`'s default is unreachable:
-- they raise on `[]`).
theorem «lilproof'min_le» (xs : List Int) (x : Int) : x ∈ xs → (xs.min?).getD 0 ≤ x := by
  intro h
  cases hm : xs.min? with
  | none => simp_all
  | some a => exact (List.le_min?_iff hm).mp (Int.le_refl a) x h
grind_pattern «lilproof'min_le» => x ∈ xs, xs.min?
theorem «lilproof'le_max» (xs : List Int) (x : Int) : x ∈ xs → x ≤ (xs.max?).getD 0 := by
  intro h
  cases hm : xs.max? with
  | none => simp_all
  | some a => exact (List.max?_le_iff hm).mp (Int.le_refl a) x h
grind_pattern «lilproof'le_max» => x ∈ xs, xs.max?
theorem «lilproof'rat_min_le» (xs : List Rat) (x : Rat) : x ∈ xs → (xs.min?).getD 0 ≤ x := by
  intro h
  cases hm : xs.min? with
  | none => simp_all
  | some a => exact (List.le_min?_iff hm).mp Rat.le_refl x h
grind_pattern «lilproof'rat_min_le» => x ∈ xs, xs.min?
theorem «lilproof'rat_le_max» (xs : List Rat) (x : Rat) : x ∈ xs → x ≤ (xs.max?).getD 0 := by
  intro h
  cases hm : xs.max? with
  | none => simp_all
  | some a => exact (List.max?_le_iff hm).mp Rat.le_refl x h
grind_pattern «lilproof'rat_le_max» => x ∈ xs, xs.max?
-- An `int | None` used as an int is `x.getD 0`, once `ok` has ruled out None.
theorem «lilproof'some_getD» (x : Option Int) : x ≠ none → some (x.getD 0) = x := by
  cases x <;> simp
grind_pattern «lilproof'some_getD» => x.getD 0
-- A loop with an invariant folds over `{s // invariant}`: its result satisfies it.
theorem «lilproof'invariant» {α : Type} {p : α → Prop} (x : Subtype p) : p x.val :=
  x.property
grind_pattern «lilproof'invariant» => x.val
-- A `Fraction` is a `Rat`; ints mixed in are cast. `grind`'s int and rational
-- arithmetic are separate, so these relate an int's order and equalities to its
-- cast's (against another cast or a numeral), and `Rat.floor` (`//`).
theorem «lilproof'cast_le» (a b : Int) : a ≤ b ↔ (a : Rat) ≤ (b : Rat) :=
  Rat.intCast_le_intCast.symm
grind_pattern «lilproof'cast_le» => (a : Rat), (b : Rat)
theorem «lilproof'cast_eq» (a b : Int) : a = b ↔ (a : Rat) = (b : Rat) :=
  Rat.intCast_inj.symm
grind_pattern «lilproof'cast_eq» => (a : Rat), (b : Rat)
theorem «lilproof'lit» (n : Nat) : (OfNat.ofNat n : Rat) = (((n : Int)) : Rat) :=
  (Rat.intCast_ofNat (a := n)).symm
theorem «lilproof'neg_lit» (n : Nat) : -(OfNat.ofNat n : Rat) = ((-(n : Int) : Int) : Rat) := by
  rw [«lilproof'lit»]; exact (Rat.intCast_neg _).symm
theorem «lilproof'cast_le_lit» (a : Int) (n : Nat) :
    (a ≤ n ↔ (a : Rat) ≤ (OfNat.ofNat n : Rat)) ∧ ((n : Int) ≤ a ↔ (OfNat.ofNat n : Rat) ≤ a) ∧
      (a = n ↔ (a : Rat) = (OfNat.ofNat n : Rat)) := by
  rw [«lilproof'lit»]
  exact ⟨Rat.intCast_le_intCast.symm, Rat.intCast_le_intCast.symm, Rat.intCast_inj.symm⟩
grind_pattern «lilproof'cast_le_lit» => (a : Rat), (OfNat.ofNat n : Rat)
theorem «lilproof'cast_le_neg_lit» (a : Int) (n : Nat) :
    (a ≤ -(n : Int) ↔ (a : Rat) ≤ -(OfNat.ofNat n : Rat)) ∧
      (-(n : Int) ≤ a ↔ -(OfNat.ofNat n : Rat) ≤ a) ∧
      (a = -(n : Int) ↔ (a : Rat) = -(OfNat.ofNat n : Rat)) := by
  rw [«lilproof'neg_lit»]
  exact ⟨Rat.intCast_le_intCast.symm, Rat.intCast_le_intCast.symm, Rat.intCast_inj.symm⟩
grind_pattern «lilproof'cast_le_neg_lit» => (a : Rat), -(OfNat.ofNat n : Rat)
theorem «lilproof'cast_add» (a b : Int) : ((a + b : Int) : Rat) = (a : Rat) + (b : Rat) :=
  Rat.intCast_add a b
grind_pattern «lilproof'cast_add» => ((a + b : Int) : Rat)
theorem «lilproof'cast_mul» (a b : Int) : ((a * b : Int) : Rat) = (a : Rat) * (b : Rat) :=
  Rat.intCast_mul a b
grind_pattern «lilproof'cast_mul» => ((a * b : Int) : Rat)
theorem «lilproof'floor» (x : Rat) : (x.floor : Rat) ≤ x ∧ x < (x.floor : Rat) + 1 := by
  refine ⟨Rat.floor_le x, ?_⟩
  have := Rat.lt_floor_add_one x
  simpa [Rat.intCast_add] using this
grind_pattern «lilproof'floor» => x.floor
-- Dividing by a positive rational: its sign, and whether it is at most 1.
theorem «lilproof'div_sign» (a b : Rat) : 0 < b → (0 ≤ a / b ↔ 0 ≤ a) ∧ (a / b ≤ 1 ↔ a ≤ b) := by
  intro hb
  constructor
  · have := Rat.div_lt_iff (a := a) (c := 0) hb
    constructor
    · intro h; apply Classical.byContradiction; intro hn
      have : a / b < 0 := this.mpr (by rw [Rat.zero_mul]; exact Rat.not_le.mp hn)
      exact absurd h (Rat.not_le.mpr this)
    · intro h; apply Classical.byContradiction; intro hn
      have := this.mp (Rat.not_le.mp hn)
      rw [Rat.zero_mul] at this
      exact absurd h (Rat.not_le.mpr this)
  · have := Rat.lt_div_iff (a := 1) (b := a) hb
    constructor
    · intro h; apply Classical.byContradiction; intro hn
      have := this.mpr (by rw [Rat.one_mul]; exact Rat.not_le.mp hn)
      exact absurd h (Rat.not_le.mpr this)
    · intro h; apply Classical.byContradiction; intro hn
      have := this.mp (Rat.not_le.mp hn)
      rw [Rat.one_mul] at this
      exact absurd h (Rat.not_le.mpr this)
grind_pattern «lilproof'div_sign» => a / b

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
-- `a in b` for strs: `a` occurs in `b` (`"" in s` always holds).
def «lilproof'infix» (a b : List Char) : Bool :=
  match b with
  | [] => a.isEmpty
  | c :: t => a.isPrefixOf (c :: t) || «lilproof'infix» a t
-- `s.split(sep)` for a non-empty `sep` (Python raises on an empty one): the
-- pieces between non-overlapping occurrences, left to right. Each step eats a
-- character, so `s.length + 1` steps suffice.
def «lilproof'split» (s sep : List Char) : List (List Char) :=
  go (s.length + 1) s []
where
  go : Nat → List Char → List Char → List (List Char)
  | 0, _, acc => [acc.reverse]
  | fuel + 1, s, acc =>
    if sep ≠ [] ∧ sep.isPrefixOf s then acc.reverse :: go fuel (s.drop sep.length) []
    else match s with
      | [] => [acc.reverse]
      | c :: t => go fuel t (c :: acc)
-- `s.lstrip(chars)` / `s.rstrip(chars)`: drop the characters in `chars` from one end.
def «lilproof'lstrip» (s chars : List Char) : List Char := s.dropWhile (fun c => chars.contains c)
def «lilproof'rstrip» (s chars : List Char) : List Char :=
  (s.reverse.dropWhile (fun c => chars.contains c)).reverse
-- `xs[xs.index(x)] == x`, once `ok` has made sure `x in xs`.
theorem «lilproof'get_idxOf» {α : Type} [BEq α] [LawfulBEq α] [Inhabited α] (xs : List α)
    (x : α) : x ∈ xs → «lilproof'get» xs (Int.ofNat (List.idxOf x xs)) = x := by
  intro h
  have hlt := List.idxOf_lt_length_of_mem h
  have hn : ¬ (Int.ofNat (List.idxOf x xs) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
  have ht : (Int.ofNat (List.idxOf x xs)).toNat = List.idxOf x xs := rfl
  simp only [«lilproof'get», «lilproof'index», hn, ite_false, ht]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_idxOf hlt
grind_pattern «lilproof'get_idxOf» => «lilproof'get» xs (Int.ofNat (List.idxOf x xs))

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
