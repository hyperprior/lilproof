set_option linter.unusedVariables false
namespace LilProof

def «midpoint» («lo» «hi» : Int) : Int :=
  («lo» + ((«hi» - «lo») / (2 : Int)))

theorem «matches_textbook_form» : ∀ («lo» «hi» : Int), ((«midpoint» «lo» «hi») = ((«lo» + «hi») / (2 : Int))) := by
  intro «lo» «hi»
  grind [«midpoint»]

end LilProof

#print axioms LilProof.«matches_textbook_form»
