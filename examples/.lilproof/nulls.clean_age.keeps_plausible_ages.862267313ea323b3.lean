-- lilproof: checked with Lean 4.36.0
import LilProofHeaderff559f39e374d0d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «clean_age» («age» : Option Int) : Int :=
  (if («age» = (none : Option Int)) then (0 : Int) else (Max.max (0 : Int) (Min.min (Option.getD «age» 0) (120 : Int))))

def «clean_age'ok» («age» : Option Int) : Bool :=
  (if («age» = (none : Option Int)) then true else (decide («age» ≠ none)))

theorem «keeps_plausible_ages» : ∀ («age» : Option Int), ((((!(decide («age» ≠ (none : Option Int))) || (decide ((«age» ≠ none) ∧ (((0 : Int) ≤ (Option.getD «age» 0)) → («age» ≠ none))))) && (decide ((«clean_age'ok» «age») = true)))) = true ∧ (((«age» ≠ (none : Option Int)) ∧ ((0 : Int) ≤ (Option.getD «age» 0) ∧ (Option.getD «age» 0) ≤ (120 : Int))) → ((some («clean_age» «age»)) = «age»))) := by
  intro «age»
  grind [«clean_age», «clean_age'ok»]

end LilProof

#print axioms LilProof.«keeps_plausible_ages»
