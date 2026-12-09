-- lilproof: checked with Lean 4.36.0
import LilProofHeader818d50c4632bb179
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «add_bias» («x» : List Int) («bias» : List Int) : List Int :=
  ((«lilproof'broadcast» «x» «bias»).getD [])

def «add_bias'ok» («x» : List Int) («bias» : List Int) : Bool :=
  (decide ((«lilproof'broadcast» «x» «bias»).isSome = true))

theorem «a_row_bias_keeps_the_shape» : ∀ («x» : List Int) («bias» : List Int), ((∀ «d'valid» ∈ «x», 0 ≤ «d'valid») → ((∀ «d'valid» ∈ «bias», 0 ≤ «d'valid») → (((decide (¬(((List.length «x» : Nat) : Int) ≠ (2 : Int)) → (-((List.length «x» : Nat) : Int) ≤ (1 : Int) ∧ (1 : Int) < ((List.length «x» : Nat) : Int))) && (if ((((List.length «x» : Nat) : Int) ≠ (2 : Int)) ∨ ((let «t'1» := («lilproof'get» «x» (1 : Int)); «bias» ≠ [«t'1»]))) then true else (decide ((«add_bias'ok» «x» «bias») = true))))) = true ∧ (if ((((List.length «x» : Nat) : Int) ≠ (2 : Int)) ∨ ((let «t'1» := («lilproof'get» «x» (1 : Int)); «bias» ≠ [«t'1»]))) then True else ((«add_bias» «x» «bias») = «x»))))) := by
  intro «x» «bias»
  first | grind [«add_bias», «add_bias'ok», «lilproof'get», «lilproof'index»] | (rcases «x» with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> rcases «bias» with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> grind [«add_bias», «add_bias'ok», «lilproof'get», «lilproof'index»])

end LilProof

#print axioms LilProof.«a_row_bias_keeps_the_shape»
