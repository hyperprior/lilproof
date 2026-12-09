-- lilproof: checked with Lean 4.36.0
import LilProofHeaderf2ea21a2d82e5795
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «midpoint» («lo» : Int) («hi» : Int) : Int :=
  («lo» + ((«hi» - «lo») / (2 : Int)))

theorem «is_between» : ∀ («lo» : Int) («hi» : Int), ((«lo» ≤ «hi») → («lo» ≤ («midpoint» «lo» «hi») ∧ («midpoint» «lo» «hi») ≤ «hi»)) := by
  intro «lo» «hi»
  grind [«midpoint»]

end LilProof

#print axioms LilProof.«is_between»
