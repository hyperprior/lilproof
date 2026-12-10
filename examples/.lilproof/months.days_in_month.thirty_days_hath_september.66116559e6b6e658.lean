-- lilproof: checked with Lean 4.36.0
import LilProofHeaderbdc9ddb9dacdf875
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «is_leap» («year» : Int) : Bool :=
  (decide (((«year» % (4 : Int)) = (0 : Int)) ∧ (((«year» % (100 : Int)) ≠ (0 : Int)) ∨ ((«year» % (400 : Int)) = (0 : Int)))))

def «days_in_month» («year» : Int) («month» : Int) : Int :=
  (if («month» = (2 : Int)) then (if ((«is_leap» «year») = true) then (29 : Int) else (28 : Int)) else (if ((«month» = (4 : Int)) ∨ («month» = (6 : Int)) ∨ («month» = (9 : Int)) ∨ («month» = (11 : Int))) then (30 : Int) else (31 : Int)))

theorem «thirty_days_hath_september» : ∀ («year» : Int), (((«days_in_month» «year» (9 : Int)) = (30 : Int)) ∧ ((«days_in_month» «year» (4 : Int)) = (30 : Int)) ∧ ((«days_in_month» «year» (6 : Int)) = (30 : Int)) ∧ ((«days_in_month» «year» (11 : Int)) = (30 : Int))) := by
  intro «year»
  grind [«is_leap», «days_in_month»]

end LilProof

#print axioms LilProof.«thirty_days_hath_september»
