-- lilproof: checked with Lean 4.36.0
import LilProofHeadere9cb91cb75f1d9d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

@[ext, grind ext] structure «Response» where
  «rating» : Int
  «channel» : List Char
  «comment» : List Char
deriving DecidableEq, Inhabited

def «percentage» («r» : «Response») : Int :=
  ((«Response».«rating» «r») * (10 : Int))

def «Response'valid» («r» : «Response») : Prop :=
  ((0 : Int) ≤ («Response».«rating» «r»)) ∧ ((«Response».«rating» «r») ≤ (10 : Int)) ∧ ((«Response».«channel» «r») ∈ ([(['e', 'm', 'a', 'i', 'l'] : List Char), (['w', 'e', 'b'] : List Char)] : List (List Char))) ∧ (((List.length («Response».«comment» «r») : Nat) : Int) ≤ (280 : Int))

theorem «a_percentage_is_between_0_and_100» : ∀ («r» : «Response»), ((«Response'valid» «r») → ((0 : Int) ≤ («percentage» «r») ∧ («percentage» «r») ≤ (100 : Int))) := by
  intro «r»
  grind [«percentage», «Response'valid»]

end LilProof

#print axioms LilProof.«a_percentage_is_between_0_and_100»
