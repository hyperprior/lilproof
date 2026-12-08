set_option linter.unusedVariables false
namespace LilProof

def «midpoint» («lo» «hi» : Int) : Int :=
  («lo» + ((«hi» - «lo») / (2 : Int)))

theorem «is_between» : ∀ («lo» «hi» : Int), ((«lo» ≤ «hi») → («lo» ≤ («midpoint» «lo» «hi») ∧ («midpoint» «lo» «hi») ≤ «hi»)) := by
  intro «lo» «hi»
  grind [«midpoint»]

end LilProof

#print axioms LilProof.«is_between»
