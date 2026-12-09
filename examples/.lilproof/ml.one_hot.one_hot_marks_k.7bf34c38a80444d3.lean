-- lilproof: checked with Lean 4.36.0
import LilProofHeader60e6621dc340ecf7
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «one_hot» («k» : Int) («n» : Int) : List Int :=
  (List.map (fun «i'1» => (if («i'1» = «k») then (1 : Int) else (0 : Int))) («lilproof'range» (0 : Int) «n»))

theorem «one_hot_marks_k» : ∀ («k» : Int) («n» : Int), (((if (¬((0 : Int) ≤ «k» ∧ «k» < «n»)) then true else (decide (-(Int.ofNat (List.length («one_hot» «k» «n»))) ≤ «k» ∧ «k» < (Int.ofNat (List.length («one_hot» «k» «n»))))))) = true ∧ (if (¬((0 : Int) ≤ «k» ∧ «k» < «n»)) then True else ((«lilproof'get» («one_hot» «k» «n») «k») = (1 : Int)))) := by
  intro «k» «n»
  grind [«one_hot», «lilproof'get», «lilproof'index», «lilproof'range»]

end LilProof

#print axioms LilProof.«one_hot_marks_k»
