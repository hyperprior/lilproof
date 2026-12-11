-- lilproof: checked with Lean 4.36.0
import LilProofHeader44fc053b89bba7f4
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «one_hot» («k» : Int) («n» : Int) : List Int :=
  (List.map (fun «i'1» => (if («i'1» = «k») then (1 : Int) else (0 : Int))) («lilproof'range» (0 : Int) «n»))

theorem «one_hot_sum_counts_k_in_range'lemma» : ∀ («k» : Int) («n» : Int), ((List.sum («one_hot» «k» «n»)) = (if ((0 : Int) ≤ «k» ∧ «k» < «n») then (1 : Int) else (0 : Int))) := by
  intro «k» «n»
  first | grind [«one_hot», «lilproof'range»] | (induction «k» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'range»]) | (induction «n» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'range»])

theorem «one_hot_sums_to_one» : ∀ («k» : Int) («n» : Int), (if (¬((0 : Int) ≤ «k» ∧ «k» < «n»)) then True else ((List.sum («one_hot» «k» «n»)) = (1 : Int))) := by
  intro «k» «n»
  first | grind [«one_hot», «lilproof'range», «one_hot_sum_counts_k_in_range'lemma»] | (induction «k» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'range», «one_hot_sum_counts_k_in_range'lemma»]) | (induction «n» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'range», «one_hot_sum_counts_k_in_range'lemma»])

end LilProof

#print axioms LilProof.«one_hot_sums_to_one»
