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

def «clean_age» («age» : Option Int) : Int :=
  (if («age» = (none : Option Int)) then (0 : Int) else (Max.max (0 : Int) (Min.min (Option.getD «age» 0) (120 : Int))))

def «clean_age'ok» («age» : Option Int) : Bool :=
  (if («age» = (none : Option Int)) then true else (decide («age» ≠ none)))

theorem «keeps_plausible_ages» : ∀ («age» : Option Int), (((decide (((«age» ≠ (none : Option Int)) → ((«age» ≠ none) ∧ (((0 : Int) ≤ (Option.getD «age» 0)) → («age» ≠ none)))) ∧ ((«clean_age'ok» «age») = true)))) = true ∧ (((«age» ≠ (none : Option Int)) ∧ ((0 : Int) ≤ (Option.getD «age» 0) ∧ (Option.getD «age» 0) ≤ (120 : Int))) → ((some («clean_age» «age»)) = «age»))) := by
  intro «age»
  grind [«clean_age», «clean_age'ok»]

end LilProof

#print axioms LilProof.«keeps_plausible_ages»
