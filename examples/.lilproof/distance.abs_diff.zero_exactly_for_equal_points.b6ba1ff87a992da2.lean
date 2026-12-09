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

def «abs_diff» («a» : Int) («b» : Int) : Int :=
  (let «abs'1» := («a» - «b»); if «abs'1» < 0 then (-«abs'1») else «abs'1»)

theorem «zero_exactly_for_equal_points» : ∀ («a» : Int) («b» : Int), (((«a» = «b») → ((«abs_diff» «a» «b») = (0 : Int))) ∧ ((«a» ≠ «b») → ((«abs_diff» «a» «b») > (0 : Int)))) := by
  intro «a» «b»
  grind [«abs_diff»]

end LilProof

#print axioms LilProof.«zero_exactly_for_equal_points»
