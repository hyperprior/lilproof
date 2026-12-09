-- lilproof: checked with Lean 4.36.0
import LilProofHeadere9cb91cb75f1d9d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «is_leap» («year» : Int) : Bool :=
  (decide (((«year» % (4 : Int)) = (0 : Int)) ∧ (((«year» % (100 : Int)) ≠ (0 : Int)) ∨ ((«year» % (400 : Int)) = (0 : Int)))))

def «days_in_month» («year» : Int) («month» : Int) : Int :=
  (if («month» = (2 : Int)) then (if ((«is_leap» «year») = true) then (29 : Int) else (28 : Int)) else (if ((«month» = (4 : Int)) ∨ («month» = (6 : Int)) ∨ («month» = (9 : Int)) ∨ («month» = (11 : Int))) then (30 : Int) else (31 : Int)))

theorem «is_a_real_month_length» : ∀ («year» : Int) («month» : Int), (((1 : Int) ≤ «month» ∧ «month» ≤ (12 : Int)) → ((28 : Int) ≤ («days_in_month» «year» «month») ∧ («days_in_month» «year» «month») ≤ (31 : Int))) := by
  intro «year» «month»
  grind [«is_leap», «days_in_month»]

end LilProof

#print axioms LilProof.«is_a_real_month_length»
