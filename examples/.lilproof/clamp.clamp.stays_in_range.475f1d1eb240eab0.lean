set_option linter.unusedVariables false
namespace LilProof

def «clamp» («lo» «hi» «x» : Int) : Int :=
  (Max.max «lo» (Min.min «hi» «x»))

theorem «stays_in_range» : ∀ («lo» «hi» «x» : Int), ((«lo» ≤ «hi») → («lo» ≤ («clamp» «lo» «hi» «x») ∧ («clamp» «lo» «hi» «x») ≤ «hi»)) := by
  intro «lo» «hi» «x»
  grind [«clamp»]

end LilProof

#print axioms LilProof.«stays_in_range»
