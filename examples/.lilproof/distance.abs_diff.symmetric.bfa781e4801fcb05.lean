namespace LilProof

def «abs_diff» («a» «b» : Int) : Int :=
  (if («a» - «b») < 0 then (-(«a» - «b»)) else («a» - «b»))

theorem «symmetric» : ∀ («a» «b» : Int), ((«abs_diff» «a» «b») = («abs_diff» «b» «a»)) := by
  intro «a» «b»
  grind [«abs_diff»]

end LilProof

#print axioms LilProof.«symmetric»
