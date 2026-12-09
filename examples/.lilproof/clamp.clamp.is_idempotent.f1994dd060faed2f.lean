-- lilproof: checked with Lean 4.36.0
import LilProofHeaderf2ea21a2d82e5795
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «clamp» («lo» : Int) («hi» : Int) («x» : Int) : Int :=
  (Max.max «lo» (Min.min «hi» «x»))

theorem «is_idempotent» : ∀ («lo» : Int) («hi» : Int) («x» : Int), ((«clamp» «lo» «hi» («clamp» «lo» «hi» «x»)) = («clamp» «lo» «hi» «x»)) := by
  intro «lo» «hi» «x»
  grind [«clamp»]

end LilProof

#print axioms LilProof.«is_idempotent»
