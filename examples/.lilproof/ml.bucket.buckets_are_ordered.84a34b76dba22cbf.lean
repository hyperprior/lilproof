-- lilproof: checked with Lean 4.36.0
import LilProofHeader2424f53307748052
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «bucket» («x» : Int) («width» : Int) : Int :=
  (Int.fdiv «x» «width»)

def «bucket'ok» («x» : Int) («width» : Int) : Bool :=
  (decide («width» ≠ 0))

theorem «buckets_are_ordered» : ∀ («x» : Int) («y» : Int) («width» : Int), (((if («width» ≤ (0 : Int)) then true else (decide (((«bucket'ok» «x» «width») = true) ∧ ((«bucket'ok» «y» «width») = true))))) = true ∧ (if («width» ≤ (0 : Int)) then True else ((«x» ≤ «y») → ((«bucket» «x» «width») ≤ («bucket» «y» «width»))))) := by
  intro «x» «y» «width»
  grind [«bucket», «bucket'ok»]

end LilProof

#print axioms LilProof.«buckets_are_ordered»
