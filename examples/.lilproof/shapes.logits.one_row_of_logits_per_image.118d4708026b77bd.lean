-- lilproof: checked with Lean 4.36.0
import LilProofHeaderbdc9ddb9dacdf875
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «logits» («images» : List Int) («weights» : List Int) («bias» : List Int) : List Int :=
  (let «flat'1» : List Int := («lilproof'rsShape» «images» [(«images».headD 0), (-(1 : Int))]); («lilproof'bcastShape» («lilproof'mmShape» «flat'1» «weights») «bias»))

def «logits'ok» («images» : List Int) («weights» : List Int) («bias» : List Int) : Bool :=
  (decide ((«images» ≠ []) ∧ ((«lilproof'rsOk» «images» [(«images».headD 0), (-(1 : Int))]) = true) ∧ («lilproof'fits» («lilproof'rsShape» «images» [(«images».headD 0), (-(1 : Int))]) = true)) && (let «flat'1» : List Int := («lilproof'rsShape» «images» [(«images».headD 0), (-(1 : Int))]); (decide ((((«lilproof'mmOk» «flat'1» «weights») = true) ∧ («lilproof'fits» («lilproof'mmShape» «flat'1» «weights») = true)) ∧ («lilproof'bcastOk» («lilproof'mmShape» «flat'1» «weights») «bias» = true) ∧ («lilproof'fits» («lilproof'bcastShape» («lilproof'mmShape» «flat'1» «weights») «bias») = true)))))

theorem «one_row_of_logits_per_image» : ∀ («b» : Int) («c» : Int) («h» : Int) («w» : Int) («k» : Int), (((if ((«b» ≤ (0 : Int)) ∨ («c» ≤ (0 : Int)) ∨ («h» ≤ (0 : Int)) ∨ («w» ≤ (0 : Int)) ∨ («k» ≤ (0 : Int))) then true else (if (¬((«lilproof'fits» ([«b», «c», «h», «w»] : List Int) = true) ∧ («lilproof'fits» ([((«c» * «h») * «w»), «k»] : List Int) = true) ∧ («lilproof'fits» ([«k»] : List Int) = true) ∧ («lilproof'fits» ([«b», «k»] : List Int) = true))) then true else (decide («lilproof'fits» ([«b», «c», «h», «w»] : List Int) = true) && (let «images'1» : List Int := ([«b», «c», «h», «w»] : List Int); (decide ((«lilproof'fits» ([((«c» * «h») * «w»), «k»] : List Int) = true) ∧ («lilproof'fits» [«k»] = true) ∧ ((«logits'ok» «images'1» ([((«c» * «h») * «w»), «k»] : List Int) [«k»]) = true)))))))) = true ∧ (if ((«b» ≤ (0 : Int)) ∨ («c» ≤ (0 : Int)) ∨ («h» ≤ (0 : Int)) ∨ («w» ≤ (0 : Int)) ∨ («k» ≤ (0 : Int))) then True else (if (¬((«lilproof'fits» ([«b», «c», «h», «w»] : List Int) = true) ∧ («lilproof'fits» ([((«c» * «h») * «w»), «k»] : List Int) = true) ∧ («lilproof'fits» ([«k»] : List Int) = true) ∧ («lilproof'fits» ([«b», «k»] : List Int) = true))) then True else (let «images'1» : List Int := ([«b», «c», «h», «w»] : List Int); ((let «t'2» := («b», «k»); («logits» «images'1» ([((«c» * «h») * «w»), «k»] : List Int) [«k»]) = [«t'2».1, «t'2».2])))))) := by
  intro «b» «c» «h» «w» «k»
  grind (splits := 24) [«logits», «logits'ok», «lilproof'fill», «lilproof'fits», «lilproof'inRange», «lilproof'int64», «lilproof'knownProd», «lilproof'prodNZ», «lilproof'prod», «lilproof'rsOk», «lilproof'rsShape», «lilproof'unknowns»]

end LilProof

#print axioms LilProof.«one_row_of_logits_per_image»
