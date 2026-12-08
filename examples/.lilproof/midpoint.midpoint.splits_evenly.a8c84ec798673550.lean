set_option linter.unusedVariables false
namespace LilProof

def «midpoint» («lo» «hi» : Int) : Int :=
  («lo» + ((«hi» - «lo») / (2 : Int)))

theorem «splits_evenly» : ∀ («lo» «hi» : Int), (let «m'1» := («midpoint» «lo» «hi»); ((«lo» ≤ «hi») → ((0 : Int) ≤ ((«hi» - «m'1») - («m'1» - «lo»)) ∧ ((«hi» - «m'1») - («m'1» - «lo»)) ≤ (1 : Int)))) := by
  intro «lo» «hi»
  grind [«midpoint»]

end LilProof

#print axioms LilProof.«splits_evenly»
