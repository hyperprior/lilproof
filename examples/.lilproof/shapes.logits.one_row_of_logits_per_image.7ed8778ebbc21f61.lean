-- lilproof: checked with Lean 4.36.0
import LilProofHeader818d50c4632bb179
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «logits» («images» : List Int) («weights» : List Int) («bias» : List Int) : List Int :=
  (let «flat'1» : List Int := ((«lilproof'reshape» «images» [(«images».headD 0), (-(1 : Int))]).getD []); ((«lilproof'broadcast» ((«lilproof'matmul» «flat'1» «weights»).getD []) «bias»).getD []))

def «logits'ok» («images» : List Int) («weights» : List Int) («bias» : List Int) : Bool :=
  (decide ((«images» ≠ []) ∧ ((«lilproof'reshape» «images» [(«images».headD 0), (-(1 : Int))]).isSome = true)) && (let «flat'1» : List Int := ((«lilproof'reshape» «images» [(«images».headD 0), (-(1 : Int))]).getD []); (decide (((«lilproof'matmul» «flat'1» «weights»).isSome = true) ∧ ((«lilproof'broadcast» ((«lilproof'matmul» «flat'1» «weights»).getD []) «bias»).isSome = true)))))

theorem «one_row_of_logits_per_image» : ∀ («b» : Int) («c» : Int) («h» : Int) («w» : Int) («k» : Int), (((if ((«b» ≤ (0 : Int)) ∨ («c» < (0 : Int)) ∨ («h» < (0 : Int)) ∨ («w» < (0 : Int)) ∨ («k» < (0 : Int))) then true else (decide ((«lilproof'zeros» ([«b», «c», «h», «w»] : List Int)).isSome = true) && (let «images'1» : List Int := ((«lilproof'zeros» ([«b», «c», «h», «w»] : List Int)).getD []); (decide (((«lilproof'zeros» ([((«c» * «h») * «w»), «k»] : List Int)).isSome = true) ∧ ((«lilproof'zeros» [«k»]).isSome = true) ∧ ((«logits'ok» «images'1» ((«lilproof'zeros» ([((«c» * «h») * «w»), «k»] : List Int)).getD []) ((«lilproof'zeros» [«k»]).getD [])) = true))))))) = true ∧ (if ((«b» ≤ (0 : Int)) ∨ («c» < (0 : Int)) ∨ («h» < (0 : Int)) ∨ («w» < (0 : Int)) ∨ («k» < (0 : Int))) then True else (let «images'1» : List Int := ((«lilproof'zeros» ([«b», «c», «h», «w»] : List Int)).getD []); ((let «t'2» := («b», «k»); («logits» «images'1» ((«lilproof'zeros» ([((«c» * «h») * «w»), «k»] : List Int)).getD []) ((«lilproof'zeros» [«k»]).getD [])) = [«t'2».1, «t'2».2]))))) := by
  intro «b» «c» «h» «w» «k»
  grind [«logits», «logits'ok», «lilproof'fill», «lilproof'knownProd», «lilproof'nonneg», «lilproof'prod», «lilproof'reshape», «lilproof'unknowns», «lilproof'zeros»]

end LilProof

#print axioms LilProof.«one_row_of_logits_per_image»
