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

def «midpoint» («lo» : Int) («hi» : Int) : Int :=
  («lo» + ((«hi» - «lo») / (2 : Int)))

theorem «splits_evenly» : ∀ («lo» : Int) («hi» : Int), (let «m'1» := («midpoint» «lo» «hi»); ((«lo» ≤ «hi») → ((0 : Int) ≤ ((«hi» - «m'1») - («m'1» - «lo»)) ∧ ((«hi» - «m'1») - («m'1» - «lo»)) ≤ (1 : Int)))) := by
  intro «lo» «hi»
  grind [«midpoint»]

end LilProof

#print axioms LilProof.«splits_evenly»
