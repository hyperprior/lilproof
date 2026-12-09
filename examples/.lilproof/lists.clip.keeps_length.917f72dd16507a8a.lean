-- lilproof: checked with Lean 4.36.0
import LilProofHeader2424f53307748052
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «clip» («xs» : List Int) («lo» : Int) («hi» : Int) : List Int :=
  (List.map (fun «x'1» => (Max.max «lo» (Min.min «hi» «x'1»))) «xs»)

theorem «keeps_length» : ∀ («xs» : List Int) («lo» : Int) («hi» : Int), (((List.length («clip» «xs» «lo» «hi») : Nat) : Int) = ((List.length «xs» : Nat) : Int)) := by
  intro «xs» «lo» «hi»
  first | grind [«clip»] | (induction «xs» <;> grind [«clip»])

end LilProof

#print axioms LilProof.«keeps_length»
