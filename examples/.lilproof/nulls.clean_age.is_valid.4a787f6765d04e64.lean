-- lilproof: checked with Lean 4.36.0
import LilProofHeaderf2ea21a2d82e5795
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «clean_age» («age» : Option Int) : Int :=
  (if («age» = (none : Option Int)) then (0 : Int) else (Max.max (0 : Int) (Min.min (Option.getD «age» 0) (120 : Int))))

def «clean_age'ok» («age» : Option Int) : Bool :=
  (if («age» = (none : Option Int)) then true else (decide («age» ≠ none)))

theorem «is_valid» : ∀ («age» : Option Int), (((decide ((«clean_age'ok» «age») = true))) = true ∧ ((0 : Int) ≤ («clean_age» «age») ∧ («clean_age» «age») ≤ (120 : Int))) := by
  intro «age»
  grind [«clean_age», «clean_age'ok»]

end LilProof

#print axioms LilProof.«is_valid»
