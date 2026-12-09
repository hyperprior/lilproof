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

def «is_leap» («year» : Int) : Bool :=
  (decide (((«year» % (4 : Int)) = (0 : Int)) ∧ (((«year» % (100 : Int)) ≠ (0 : Int)) ∨ ((«year» % (400 : Int)) = (0 : Int)))))

def «days_in_month» («year» : Int) («month» : Int) : Int :=
  (if («month» = (2 : Int)) then (if ((«is_leap» «year») = true) then (29 : Int) else (28 : Int)) else (if ((«month» = (4 : Int)) ∨ («month» = (6 : Int)) ∨ («month» = (9 : Int)) ∨ («month» = (11 : Int))) then (30 : Int) else (31 : Int)))

theorem «february_follows_leap_years» : ∀ («year» : Int), (let «leap'1» : Bool := decide ((«is_leap» «year») = true); (((«leap'1» = true) → ((«days_in_month» «year» (2 : Int)) = (29 : Int))) ∧ ((¬(«leap'1» = true)) → ((«days_in_month» «year» (2 : Int)) = (28 : Int))))) := by
  intro «year»
  grind [«is_leap», «days_in_month»]

end LilProof

#print axioms LilProof.«february_follows_leap_years»
