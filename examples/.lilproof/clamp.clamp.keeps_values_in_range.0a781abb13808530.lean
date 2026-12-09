-- lilproof: checked with Lean 4.36.0
import LilProofHeader818d50c4632bb179
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «clamp» («lo» : Int) («hi» : Int) («x» : Int) : Int :=
  (Max.max «lo» (Min.min «hi» «x»))

theorem «keeps_values_in_range» : ∀ («lo» : Int) («hi» : Int) («x» : Int), ((«lo» ≤ «x» ∧ «x» ≤ «hi») → ((«clamp» «lo» «hi» «x») = «x»)) := by
  intro «lo» «hi» «x»
  grind [«clamp»]

end LilProof

#print axioms LilProof.«keeps_values_in_range»
