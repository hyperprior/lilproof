-- lilproof: checked with Lean 4.36.0
import LilProofHeaderbdc9ddb9dacdf875
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «one_hot» («k» : Int) («n» : Int) : List Int :=
  (List.map (fun «i'1» => (if («i'1» = «k») then (1 : Int) else (0 : Int))) («lilproof'range» (0 : Int) «n»))

theorem «one_hot_is_zero_elsewhere» : ∀ («k» : Int) («n» : Int), (((if (¬((0 : Int) ≤ «k» ∧ «k» < «n»)) then true else (decide (((List.all («lilproof'range» (0 : Int) «n») (fun «i'2» => decide ((«i'2» ≠ «k») → (-((List.length («one_hot» «k» «n») : Nat) : Int) ≤ «i'2» ∧ «i'2» < ((List.length («one_hot» «k» «n») : Nat) : Int))))) = true) ∨ ((List.foldr (fun «i'2» «rest'3» => decide (if («i'2» ≠ «k») then ((-((List.length («one_hot» «k» «n») : Nat) : Int) ≤ «i'2» ∧ «i'2» < ((List.length («one_hot» «k» «n») : Nat) : Int)) ∧ (((«lilproof'get» («one_hot» «k» «n») «i'2») = (0 : Int)) → («rest'3» = true))) else («rest'3» = true))) true («lilproof'range» (0 : Int) «n»)) = true))))) = true ∧ (if (¬((0 : Int) ≤ «k» ∧ «k» < «n»)) then True else ((List.all (List.filter (fun «i'1» => decide («i'1» ≠ «k»)) («lilproof'range» (0 : Int) «n»)) (fun «i'1» => decide ((«lilproof'get» («one_hot» «k» «n») «i'1») = (0 : Int)))) = true))) := by
  intro «k» «n»
  first | grind [«one_hot», «lilproof'get», «lilproof'index», «lilproof'range»] | (induction «k» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'get», «lilproof'index», «lilproof'range»]) | (induction «n» using «lilproof'int_induction» <;> grind [«one_hot», «lilproof'get», «lilproof'index», «lilproof'range»])

end LilProof

#print axioms LilProof.«one_hot_is_zero_elsewhere»
