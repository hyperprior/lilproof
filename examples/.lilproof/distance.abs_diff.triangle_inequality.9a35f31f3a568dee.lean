-- lilproof: checked with Lean 4.36.0
import LilProofHeader60e6621dc340ecf7
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «abs_diff» («a» : Int) («b» : Int) : Int :=
  (let «abs'1» := («a» - «b»); if «abs'1» < 0 then (-«abs'1») else «abs'1»)

theorem «triangle_inequality» : ∀ («a» : Int) («b» : Int) («c» : Int), ((«abs_diff» «a» «c») ≤ ((«abs_diff» «a» «b») + («abs_diff» «b» «c»))) := by
  intro «a» «b» «c»
  grind [«abs_diff»]

end LilProof

#print axioms LilProof.«triangle_inequality»
