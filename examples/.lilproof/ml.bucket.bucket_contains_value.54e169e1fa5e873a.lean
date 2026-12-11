-- lilproof: checked with Lean 4.36.0
import LilProofHeader44fc053b89bba7f4
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «bucket» («x» : Int) («width» : Int) : Int :=
  (Int.fdiv «x» «width»)

def «bucket'ok» («x» : Int) («width» : Int) : Bool :=
  (decide («width» ≠ 0))

theorem «bucket_contains_value» : ∀ («x» : Int) («width» : Int), (((if («width» ≤ (0 : Int)) then true else (decide (((«bucket'ok» «x» «width») = true) ∧ ((((«bucket» «x» «width») * «width») ≤ «x») → ((«bucket'ok» «x» «width») = true)))))) = true ∧ (if («width» ≤ (0 : Int)) then True else (((«bucket» «x» «width») * «width») ≤ «x» ∧ «x» < (((«bucket» «x» «width») + (1 : Int)) * «width»)))) := by
  intro «x» «width»
  grind [«bucket», «bucket'ok»]

end LilProof

#print axioms LilProof.«bucket_contains_value»
