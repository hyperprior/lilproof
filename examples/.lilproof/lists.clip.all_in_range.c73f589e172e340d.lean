-- lilproof: checked with Lean 4.36.0
import LilProofHeader2424f53307748052
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «clip» («xs» : List Int) («lo» : Int) («hi» : Int) : List Int :=
  (List.map (fun «x'1» => (Max.max «lo» (Min.min «hi» «x'1»))) «xs»)

theorem «all_in_range» : ∀ («xs» : List Int) («lo» : Int) («hi» : Int), ((«lo» ≤ «hi») → ((List.all («clip» «xs» «lo» «hi») (fun «y'1» => decide («lo» ≤ «y'1» ∧ «y'1» ≤ «hi»))) = true)) := by
  intro «xs» «lo» «hi»
  first | grind [«clip»] | (induction «xs» <;> grind [«clip»])

end LilProof

#print axioms LilProof.«all_in_range»
