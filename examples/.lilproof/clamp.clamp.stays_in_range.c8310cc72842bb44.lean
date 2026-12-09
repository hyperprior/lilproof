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

def «clamp» («lo» : Int) («hi» : Int) («x» : Int) : Int :=
  (Max.max «lo» (Min.min «hi» «x»))

theorem «stays_in_range» : ∀ («lo» : Int) («hi» : Int) («x» : Int), ((«lo» ≤ «hi») → («lo» ≤ («clamp» «lo» «hi» «x») ∧ («clamp» «lo» «hi» «x») ≤ «hi»)) := by
  intro «lo» «hi» «x»
  grind [«clamp»]

end LilProof

#print axioms LilProof.«stays_in_range»
