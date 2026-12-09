-- lilproof: checked with Lean 4.36.0
import LilProofHeadere9cb91cb75f1d9d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «encode» («label» : Int) («labels» : List Int) : Int :=
  ((List.idxOf «label» «labels» : Nat) : Int)

def «encode'ok» («label» : Int) («labels» : List Int) : Bool :=
  (decide («label» ∈ «labels»))

def «decode» («code» : Int) («labels» : List Int) : Int :=
  («lilproof'get» «labels» «code»)

def «decode'ok» («code» : Int) («labels» : List Int) : Bool :=
  (decide (-((List.length «labels» : Nat) : Int) ≤ «code» ∧ «code» < ((List.length «labels» : Nat) : Int)))

theorem «decoding_inverts_encoding» : ∀ («label» : Int) («labels» : List Int), (((if («label» ∉ «labels») then true else (decide (((«encode'ok» «label» «labels») = true) ∧ ((«decode'ok» («encode» «label» «labels») «labels») = true))))) = true ∧ (if («label» ∉ «labels») then True else ((«decode» («encode» «label» «labels») «labels») = «label»))) := by
  intro «label» «labels»
  first | grind [«encode», «encode'ok», «decode», «decode'ok», «lilproof'get», «lilproof'index»] | (induction «labels» <;> grind [«encode», «encode'ok», «decode», «decode'ok», «lilproof'get», «lilproof'index»])

end LilProof

#print axioms LilProof.«decoding_inverts_encoding»
