-- lilproof: checked with Lean 4.36.0
set_option linter.unusedVariables false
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

def «is_leap» («year» : Int) : Bool :=
  (decide (((«year» % (4 : Int)) = (0 : Int)) ∧ (((«year» % (100 : Int)) ≠ (0 : Int)) ∨ ((«year» % (400 : Int)) = (0 : Int)))))

def «days_in_month» («year» : Int) («month» : Int) : Int :=
  (if («month» = (2 : Int)) then (if ((«is_leap» «year») = true) then (29 : Int) else (28 : Int)) else (if ((«month» = (4 : Int)) ∨ («month» = (6 : Int)) ∨ («month» = (9 : Int)) ∨ («month» = (11 : Int))) then (30 : Int) else (31 : Int)))

theorem «february_follows_leap_years» : ∀ («year» : Int), (let «leap'1» : Bool := decide ((«is_leap» «year») = true); (((«leap'1» = true) → ((«days_in_month» «year» (2 : Int)) = (29 : Int))) ∧ ((¬(«leap'1» = true)) → ((«days_in_month» «year» (2 : Int)) = (28 : Int))))) := by
  intro «year»
  grind [«is_leap», «days_in_month»]

end LilProof

#print axioms LilProof.«february_follows_leap_years»
