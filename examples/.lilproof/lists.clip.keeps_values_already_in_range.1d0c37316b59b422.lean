-- lilproof: checked with Lean 4.36.0
import LilProofHeader44fc053b89bba7f4
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «clip» («xs» : List Int) («lo» : Int) («hi» : Int) : List Int :=
  (List.map (fun «x'1» => (Max.max «lo» (Min.min «hi» «x'1»))) «xs»)

theorem «keeps_values_already_in_range» : ∀ («xs» : List Int) («lo» : Int) («hi» : Int), (((List.all «xs» (fun «x'1» => decide («lo» ≤ «x'1» ∧ «x'1» ≤ «hi»))) = true) → ((«clip» «xs» «lo» «hi») = «xs»)) := by
  intro «xs» «lo» «hi»
  first | grind [«clip»] | (induction «xs» <;> grind [«clip»])

end LilProof

#print axioms LilProof.«keeps_values_already_in_range»
