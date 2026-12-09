-- lilproof: checked with Lean 4.36.0
import LilProofHeader818d50c4632bb179
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

@[ext, grind ext] structure «Response» where
  «rating» : Int
  «channel» : List Char
  «comment» : List Char
deriving DecidableEq, Inhabited

def «total_rating» («rs» : List «Response») : Int :=
  (List.sum (List.map (fun «r'1» => («Response».«rating» «r'1»)) «rs»))

def «Response'valid» («r» : «Response») : Prop :=
  ((0 : Int) ≤ («Response».«rating» «r»)) ∧ ((«Response».«rating» «r») ≤ (10 : Int)) ∧ ((«Response».«channel» «r») ∈ ([(['e', 'm', 'a', 'i', 'l'] : List Char), (['w', 'e', 'b'] : List Char)] : List (List Char))) ∧ (((List.length («Response».«comment» «r») : Nat) : Int) ≤ (280 : Int))

theorem «ratings_add_up_to_at_most_10_each» : ∀ («rs» : List «Response»), ((∀ «x'valid» ∈ «rs», («Response'valid» «x'valid»)) → ((0 : Int) ≤ («total_rating» «rs») ∧ («total_rating» «rs») ≤ ((10 : Int) * ((List.length «rs» : Nat) : Int)))) := by
  intro «rs»
  first | grind [«total_rating», «Response'valid»] | (induction «rs» <;> grind [«total_rating», «Response'valid»])

end LilProof

#print axioms LilProof.«ratings_add_up_to_at_most_10_each»
