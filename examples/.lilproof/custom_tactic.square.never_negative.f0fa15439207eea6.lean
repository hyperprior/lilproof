set_option linter.unusedVariables false
namespace LilProof

def «square» («x» : Int) : Int :=
  («x» * «x»)

theorem «never_negative» : ∀ («x» : Int), ((«square» «x») ≥ (0 : Int)) := by
  intro «x»
  unfold square
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

end LilProof

#print axioms LilProof.«never_negative»
