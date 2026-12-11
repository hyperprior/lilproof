-- lilproof: checked with Lean 4.36.0
import LilProofHeader44fc053b89bba7f4
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «spread» («x» : Int) («y» : Int) : Int :=
  (((«x» * «x») + («y» * «y»)) - (((2 : Int) * «x») * «y»))

theorem «never_negative» : ∀ («x» : Int) («y» : Int), ((«spread» «x» «y») ≥ (0 : Int)) := by
  intro «x» «y»
  unfold spread
  have h : 0 ≤ (x - y) * (x - y) := by grind
  grind

end LilProof

#print axioms LilProof.«never_negative»
