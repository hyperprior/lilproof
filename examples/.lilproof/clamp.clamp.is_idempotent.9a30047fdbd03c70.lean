set_option linter.unusedVariables false
namespace LilProof

def «clamp» («lo» «hi» «x» : Int) : Int :=
  (Max.max «lo» (Min.min «hi» «x»))

theorem «is_idempotent» : ∀ («lo» «hi» «x» : Int), ((«clamp» «lo» «hi» («clamp» «lo» «hi» «x»)) = («clamp» «lo» «hi» «x»)) := by
  intro «lo» «hi» «x»
  grind [«clamp»]

end LilProof

#print axioms LilProof.«is_idempotent»
