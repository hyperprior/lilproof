set_option linter.unusedVariables false
namespace LilProof

def «clamp» («lo» «hi» «x» : Int) : Int :=
  (Max.max «lo» (Min.min «hi» «x»))

theorem «keeps_values_in_range» : ∀ («lo» «hi» «x» : Int), ((«lo» ≤ «x» ∧ «x» ≤ «hi») → ((«clamp» «lo» «hi» «x») = «x»)) := by
  intro «lo» «hi» «x»
  grind [«clamp»]

end LilProof

#print axioms LilProof.«keeps_values_in_range»
