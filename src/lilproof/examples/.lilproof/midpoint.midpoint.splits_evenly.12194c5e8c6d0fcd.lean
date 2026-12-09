-- lilproof: checked with Lean 4.36.0
import LilProofHeaderff559f39e374d0d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «midpoint» («lo» : Int) («hi» : Int) : Int :=
  («lo» + ((«hi» - «lo») / (2 : Int)))

theorem «splits_evenly» : ∀ («lo» : Int) («hi» : Int), (let «m'1» := («midpoint» «lo» «hi»); ((«lo» ≤ «hi») → ((0 : Int) ≤ ((«hi» - «m'1») - («m'1» - «lo»)) ∧ ((«hi» - «m'1») - («m'1» - «lo»)) ≤ (1 : Int)))) := by
  intro «lo» «hi»
  grind [«midpoint»]

end LilProof

#print axioms LilProof.«splits_evenly»
