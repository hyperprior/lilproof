-- lilproof: checked with Lean 4.36.0
import LilProofHeader44fc053b89bba7f4
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

@[ext, grind ext] structure «Response» where
  «rating» : Int
  «channel» : List Char
  «comment» : List Char
deriving DecidableEq, Inhabited

def «implies_promoter» («r» : «Response») : Bool :=
  (decide ((«Response».«rating» «r») ≥ (9 : Int)))

def «Response'valid» («r» : «Response») : Prop :=
  ((0 : Int) ≤ («Response».«rating» «r»)) ∧ ((«Response».«rating» «r») ≤ (10 : Int)) ∧ ((«Response».«channel» «r») ∈ ([(['e', 'm', 'a', 'i', 'l'] : List Char), (['w', 'e', 'b'] : List Char)] : List (List Char))) ∧ (((List.length («Response».«comment» «r») : Nat) : Int) ≤ (280 : Int))

theorem «promoters_rate_9_or_10» : ∀ («r» : «Response»), ((«Response'valid» «r») → ((((«implies_promoter» «r») = true) ↔ ((«Response».«rating» «r») ∈ ([(9 : Int), (10 : Int)] : List Int))))) := by
  intro «r»
  grind [«implies_promoter», «Response'valid»]

end LilProof

#print axioms LilProof.«promoters_rate_9_or_10»
