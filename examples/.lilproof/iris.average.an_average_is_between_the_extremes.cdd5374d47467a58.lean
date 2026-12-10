-- lilproof: checked with Lean 4.36.0
import LilProofHeaderd5f1c3693012e4f9
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «average» («values» : List Rat) : Rat :=
  (((0 : Rat) + List.sum «values») / ((((List.length «values» : Nat) : Int) : Int) : Rat))

def «average'ok» («values» : List Rat) : Bool :=
  (decide (((((List.length «values» : Nat) : Int) : Int) : Rat) ≠ 0))

theorem «an_average_is_between_the_extremes» : ∀ («values» : List Rat), (((if (((List.length «values» : Nat) : Int) = (0 : Int)) then true else (decide ((«values» ≠ []) ∧ (((«average'ok» «values») = true) ∧ ((((List.min? «values»).getD (0 : Rat)) ≤ («average» «values»)) → («values» ≠ []))))))) = true ∧ (if (((List.length «values» : Nat) : Int) = (0 : Int)) then True else (((List.min? «values»).getD (0 : Rat)) ≤ («average» «values») ∧ («average» «values») ≤ ((List.max? «values»).getD (0 : Rat))))) := by
  intro «values»
  first | grind [«average», «average'ok»] | (induction «values» <;> grind [«average», «average'ok»])

end LilProof

#print axioms LilProof.«an_average_is_between_the_extremes»
