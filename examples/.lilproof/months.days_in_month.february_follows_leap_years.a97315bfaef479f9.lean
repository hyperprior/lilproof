-- lilproof: checked with Lean 4.36.0
import LilProofHeaderff559f39e374d0d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «is_leap» («year» : Int) : Bool :=
  (decide (((«year» % (4 : Int)) = (0 : Int)) ∧ (((«year» % (100 : Int)) ≠ (0 : Int)) ∨ ((«year» % (400 : Int)) = (0 : Int)))))

def «days_in_month» («year» : Int) («month» : Int) : Int :=
  (if («month» = (2 : Int)) then (if ((«is_leap» «year») = true) then (29 : Int) else (28 : Int)) else (if ((«month» = (4 : Int)) ∨ («month» = (6 : Int)) ∨ («month» = (9 : Int)) ∨ («month» = (11 : Int))) then (30 : Int) else (31 : Int)))

theorem «february_follows_leap_years» : ∀ («year» : Int), (let «leap'1» : Bool := decide ((«is_leap» «year») = true); (((«leap'1» = true) → ((«days_in_month» «year» (2 : Int)) = (29 : Int))) ∧ ((¬(«leap'1» = true)) → ((«days_in_month» «year» (2 : Int)) = (28 : Int))))) := by
  intro «year»
  grind [«is_leap», «days_in_month»]

end LilProof

#print axioms LilProof.«february_follows_leap_years»
