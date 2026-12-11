-- lilproof: checked with Lean 4.36.0
import LilProofHeader44fc053b89bba7f4
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «midpoint» («lo» : Int) («hi» : Int) : Int :=
  («lo» + ((«hi» - «lo») / (2 : Int)))

theorem «matches_textbook_form» : ∀ («lo» : Int) («hi» : Int), ((«midpoint» «lo» «hi») = ((«lo» + «hi») / (2 : Int))) := by
  intro «lo» «hi»
  grind [«midpoint»]

end LilProof

#print axioms LilProof.«matches_textbook_form»
