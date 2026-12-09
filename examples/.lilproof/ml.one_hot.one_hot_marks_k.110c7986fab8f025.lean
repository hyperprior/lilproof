-- lilproof: checked with Lean 4.36.0
import LilProofHeader818d50c4632bb179
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «one_hot» («k» : Int) («n» : Int) : List Int :=
  (List.map (fun «i'1» => (if («i'1» = «k») then (1 : Int) else (0 : Int))) («lilproof'range» (0 : Int) «n»))

theorem «one_hot_marks_k» : ∀ («k» : Int) («n» : Int), (((if (¬((0 : Int) ≤ «k» ∧ «k» < «n»)) then true else (decide (-((List.length («one_hot» «k» «n») : Nat) : Int) ≤ «k» ∧ «k» < ((List.length («one_hot» «k» «n») : Nat) : Int))))) = true ∧ (if (¬((0 : Int) ≤ «k» ∧ «k» < «n»)) then True else ((«lilproof'get» («one_hot» «k» «n») «k») = (1 : Int)))) := by
  intro «k» «n»
  first | grind [«one_hot», «lilproof'get», «lilproof'index», «lilproof'range»] | (induction «k» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'get», «lilproof'index», «lilproof'range»]) | (induction «n» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'get», «lilproof'index», «lilproof'range»])

end LilProof

#print axioms LilProof.«one_hot_marks_k»
