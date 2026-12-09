-- lilproof: checked with Lean 4.36.0
import LilProofHeader2424f53307748052
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «min_max_scale» («xs» : List Int) : List Rat :=
  (let «tuple'1» : (Int × Int) := (((List.min? «xs»).getD (0 : Int)), ((List.max? «xs»).getD (0 : Int))); let «lo'2» := «tuple'1».1; let «hi'3» := «tuple'1».2; (List.map (fun «x'4» => ((((«x'4» : Int) : Rat) - ((«lo'2» : Int) : Rat)) / (((«hi'3» : Int) : Rat) - ((«lo'2» : Int) : Rat)))) «xs»))

def «min_max_scale'ok» («xs» : List Int) : Bool :=
  (decide ((«xs» ≠ []) ∧ («xs» ≠ [])) && (let «tuple'1» : (Int × Int) := (((List.min? «xs»).getD (0 : Int)), ((List.max? «xs»).getD (0 : Int))); let «lo'2» := «tuple'1».1; let «hi'3» := «tuple'1».2; (decide ((List.all «xs» (fun «x'5» => decide ((((«hi'3» : Int) : Rat) - ((«lo'2» : Int) : Rat)) ≠ 0))) = true))))

theorem «scaled_values_in_unit_interval» : ∀ («xs» : List Int), (((decide (¬(((List.length «xs» : Nat) : Int) = (0 : Int)) → ((«xs» ≠ []) ∧ («xs» ≠ []))) && (if ((((List.length «xs» : Nat) : Int) = (0 : Int)) ∨ (((List.min? «xs»).getD (0 : Int)) = ((List.max? «xs»).getD (0 : Int)))) then true else (decide ((«min_max_scale'ok» «xs») = true))))) = true ∧ (if ((((List.length «xs» : Nat) : Int) = (0 : Int)) ∨ (((List.min? «xs»).getD (0 : Int)) = ((List.max? «xs»).getD (0 : Int)))) then True else ((List.all («min_max_scale» «xs») (fun «v'1» => decide ((0 : Rat) ≤ «v'1» ∧ «v'1» ≤ (1 : Rat)))) = true))) := by
  intro «xs»
  first | grind [«min_max_scale», «min_max_scale'ok»] | (induction «xs» <;> grind [«min_max_scale», «min_max_scale'ok»])

end LilProof

#print axioms LilProof.«scaled_values_in_unit_interval»
