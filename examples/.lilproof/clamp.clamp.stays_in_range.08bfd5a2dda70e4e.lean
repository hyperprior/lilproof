-- lilproof: checked with Lean 4.36.0
import LilProofHeaderbdc9ddb9dacdf875
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «clamp» («lo» : Int) («hi» : Int) («x» : Int) : Int :=
  (Max.max «lo» (Min.min «hi» «x»))

theorem «stays_in_range» : ∀ («lo» : Int) («hi» : Int) («x» : Int), ((«lo» ≤ «hi») → («lo» ≤ («clamp» «lo» «hi» «x») ∧ («clamp» «lo» «hi» «x») ≤ «hi»)) := by
  intro «lo» «hi» «x»
  grind [«clamp»]

end LilProof

#print axioms LilProof.«stays_in_range»
