-- lilproof: checked with Lean 4.36.0
import LilProofHeader60e6621dc340ecf7
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «mean» («a» : Int) («b» : Int) : Rat :=
  ((((«a» : Int) : Rat) + ((«b» : Int) : Rat)) / (2 : Rat))

def «mean'ok» («a» : Int) («b» : Int) : Bool :=
  (decide ((2 : Rat) ≠ 0))

theorem «stays_between» : ∀ («a» : Int) («b» : Int), (((decide ((«mean'ok» «a» «b») = true))) = true ∧ ((«a» ≤ «b») → (((«a» : Int) : Rat) ≤ («mean» «a» «b») ∧ («mean» «a» «b») ≤ ((«b» : Int) : Rat)))) := by
  intro «a» «b»
  grind [«mean», «mean'ok»]

end LilProof

#print axioms LilProof.«stays_between»
