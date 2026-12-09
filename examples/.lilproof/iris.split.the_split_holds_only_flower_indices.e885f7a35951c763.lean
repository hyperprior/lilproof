-- lilproof: checked with Lean 4.36.0
import LilProofHeader2424f53307748052
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «split» («n» : Int) : (List Int × List Int) :=
  ((List.map (fun «i'1» => «i'1») (List.filter (fun «i'1» => decide ((«i'1» % (3 : Int)) ≠ (0 : Int))) («lilproof'range» (0 : Int) «n»))), (List.map (fun «i'2» => «i'2») (List.filter (fun «i'2» => decide ((«i'2» % (3 : Int)) = (0 : Int))) («lilproof'range» (0 : Int) «n»))))

theorem «the_split_holds_only_flower_indices» : ∀ («n» : Int), (let «tuple'1» : (List Int × List Int) := («split» «n»); let «train'2» : List Int := «tuple'1».1; let «test'3» : List Int := «tuple'1».2; ((List.all («train'2» ++ «test'3») (fun «i'4» => decide ((0 : Int) ≤ «i'4» ∧ «i'4» < «n»))) = true)) := by
  intro «n»
  grind [«split», «lilproof'range»]

end LilProof

#print axioms LilProof.«the_split_holds_only_flower_indices»
