set_option linter.unusedVariables false
namespace LilProof

def «abs_diff» («a» «b» : Int) : Int :=
  (let «abs'1» := («a» - «b»); if «abs'1» < 0 then (-«abs'1») else «abs'1»)

theorem «zero_exactly_for_equal_points» : ∀ («a» «b» : Int), (((«a» = «b») → ((«abs_diff» «a» «b») = (0 : Int))) ∧ ((«a» ≠ «b») → ((«abs_diff» «a» «b») > (0 : Int)))) := by
  intro «a» «b»
  grind [«abs_diff»]

end LilProof

#print axioms LilProof.«zero_exactly_for_equal_points»
