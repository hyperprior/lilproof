-- lilproof: checked with Lean 4.36.0
import LilProofHeaderff559f39e374d0d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «in_test» («key» : Int) : Bool :=
  (decide ((«key» % (10 : Int)) < (2 : Int)))

def «split» («keys» : List Int) : (List Int × List Int) :=
  ((List.map (fun «k'1» => «k'1») (List.filter (fun «k'1» => decide (¬((«in_test» «k'1») = true))) «keys»)), (List.map (fun «k'2» => «k'2») (List.filter (fun «k'2» => decide ((«in_test» «k'2») = true)) «keys»)))

theorem «split_covers_keys» : ∀ («keys» : List Int), (let «tuple'1» : (List Int × List Int) := («split» «keys»); let «train'2» : List Int := «tuple'1».1; let «test'3» : List Int := «tuple'1».2; (((Int.ofNat (List.length «train'2»)) + (Int.ofNat (List.length «test'3»))) = (Int.ofNat (List.length «keys»)))) := by
  intro «keys»
  first | grind [«in_test», «split»] | (induction «keys» <;> grind [«in_test», «split»])

end LilProof

#print axioms LilProof.«split_covers_keys»
