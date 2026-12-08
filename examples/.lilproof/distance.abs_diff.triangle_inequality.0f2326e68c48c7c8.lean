set_option linter.unusedVariables false
namespace LilProof

def «abs_diff» («a» «b» : Int) : Int :=
  (let «abs'1» := («a» - «b»); if «abs'1» < 0 then (-«abs'1») else «abs'1»)

theorem «triangle_inequality» : ∀ («a» «b» «c» : Int), ((«abs_diff» «a» «c») ≤ ((«abs_diff» «a» «b») + («abs_diff» «b» «c»))) := by
  intro «a» «b» «c»
  grind [«abs_diff»]

end LilProof

#print axioms LilProof.«triangle_inequality»
