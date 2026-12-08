namespace LilProof

def «abs_diff» («a» «b» : Int) : Int :=
  (if («a» - «b») < 0 then (-(«a» - «b»)) else («a» - «b»))

theorem «triangle_inequality» : ∀ («a» «b» «c» : Int), ((«abs_diff» «a» «c») ≤ ((«abs_diff» «a» «b») + («abs_diff» «b» «c»))) := by
  intro «a» «b» «c»
  grind [«abs_diff»]

end LilProof

#print axioms LilProof.«triangle_inequality»
