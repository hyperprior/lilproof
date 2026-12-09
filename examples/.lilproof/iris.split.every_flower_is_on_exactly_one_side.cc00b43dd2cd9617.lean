-- lilproof: checked with Lean 4.36.0
import LilProofHeadere9cb91cb75f1d9d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «split» («n» : Int) : (List Int × List Int) :=
  ((List.filter (fun «i'1» => decide ((«i'1» % (3 : Int)) ≠ (0 : Int))) («lilproof'range» (0 : Int) «n»)), (List.filter (fun «i'2» => decide ((«i'2» % (3 : Int)) = (0 : Int))) («lilproof'range» (0 : Int) «n»)))

theorem «every_flower_is_on_exactly_one_side» : ∀ («n» : Int), (let «tuple'1» : (List Int × List Int) := («split» «n»); let «train'2» : List Int := «tuple'1».1; let «test'3» : List Int := «tuple'1».2; ((List.all («lilproof'range» (0 : Int) «n») (fun «i'4» => decide (¬((«i'4» ∈ «train'2») ↔ («i'4» ∈ «test'3»))))) = true)) := by
  intro «n»
  first | grind [«split», «lilproof'range»] | (induction «n» using «lilproof'int_induction» <;> grind [«split», «lilproof'range»])

end LilProof

#print axioms LilProof.«every_flower_is_on_exactly_one_side»
