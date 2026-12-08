namespace LilProof

def «abs_diff» («a» «b» : Int) : Int :=
  (if («a» - «b») < 0 then (-(«a» - «b»)) else («a» - «b»))

theorem «zero_exactly_for_equal_points» : ∀ («a» «b» : Int), (((«a» = «b») → ((«abs_diff» «a» «b») = (0 : Int))) ∧ ((«a» ≠ «b») → ((«abs_diff» «a» «b») > (0 : Int)))) := by
  intro «a» «b»
  grind [«abs_diff»]

end LilProof

#print axioms LilProof.«zero_exactly_for_equal_points»
