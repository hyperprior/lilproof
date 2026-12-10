-- lilproof: checked with Lean 4.36.0
import LilProofHeaderbdc9ddb9dacdf875
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «one_hot» («k» : Int) («n» : Int) : List Int :=
  (List.map (fun «i'1» => (if («i'1» = «k») then (1 : Int) else (0 : Int))) («lilproof'range» (0 : Int) «n»))

theorem «one_hot_has_length_n» : ∀ («k» : Int) («n» : Int), (((0 : Int) ≤ «n») → (((List.length («one_hot» «k» «n») : Nat) : Int) = «n»)) := by
  intro «k» «n»
  first | grind [«one_hot», «lilproof'range»] | (induction «k» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'range»]) | (induction «n» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'range»])

end LilProof

#print axioms LilProof.«one_hot_has_length_n»
