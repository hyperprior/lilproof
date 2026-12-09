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

def «has_responses» («rs» : List «Response») : Bool :=
  (decide (((List.length «rs» : Nat) : Int) > (0 : Int)))

@[ext, grind ext] structure «Summary» where
  «responses» : Int
  «mean_rating» : Rat
deriving DecidableEq, Inhabited

def «total_rating» («rs» : List «Response») : Int :=
  (List.sum (List.map (fun «r'1» => («Response».«rating» «r'1»)) «rs»))

def «summarize» («rs» : List «Response») : «Summary» :=
  («Summary».mk ((List.length «rs» : Nat) : Int) ((((«total_rating» «rs») : Int) : Rat) / ((((List.length «rs» : Nat) : Int) : Int) : Rat)))

def «summarize'ok» («rs» : List «Response») : Bool :=
  ((«has_responses» «rs») && (decide ((((((List.length «rs» : Nat) : Int) : Int) : Rat) ≠ 0) ∧ ((1 : Int) ≤ ((List.length «rs» : Nat) : Int)) ∧ ((0 : Rat) ≤ ((((«total_rating» «rs») : Int) : Rat) / ((((List.length «rs» : Nat) : Int) : Int) : Rat))) ∧ (((((«total_rating» «rs») : Int) : Rat) / ((((List.length «rs» : Nat) : Int) : Int) : Rat)) ≤ (10 : Rat)))))

def «Response'valid» («r» : «Response») : Prop :=
  ((0 : Int) ≤ («Response».«rating» «r»)) ∧ ((«Response».«rating» «r») ≤ (10 : Int)) ∧ ((«Response».«channel» «r») ∈ ([(['e', 'm', 'a', 'i', 'l'] : List Char), (['w', 'e', 'b'] : List Char)] : List (List Char))) ∧ (((List.length («Response».«comment» «r») : Nat) : Int) ≤ (280 : Int))

theorem «ratings_add_up_to_at_most_10_each'lemma» : ∀ («rs» : List «Response»), ((∀ «x'valid» ∈ «rs», («Response'valid» «x'valid»)) → ((0 : Int) ≤ («total_rating» «rs») ∧ («total_rating» «rs») ≤ ((10 : Int) * ((List.length «rs» : Nat) : Int)))) := by
  intro «rs»
  first | grind [«has_responses», «total_rating», «summarize», «summarize'ok», «Response'valid»] | (induction «rs» <;> grind [«has_responses», «total_rating», «summarize», «summarize'ok», «Response'valid»])

theorem «summarizing_never_fails_validation» : ∀ («rs» : List «Response»), ((∀ «x'valid» ∈ «rs», («Response'valid» «x'valid»)) → (((if (¬((«has_responses» «rs») = true)) then true else (decide ((«summarize'ok» «rs») = true)))) = true ∧ (if (¬((«has_responses» «rs») = true)) then True else ((«Summary».«responses» («summarize» «rs»)) = ((List.length «rs» : Nat) : Int))))) := by
  intro «rs»
  first | grind [«has_responses», «total_rating», «summarize», «summarize'ok», «Response'valid», «ratings_add_up_to_at_most_10_each'lemma»] | (induction «rs» <;> grind [«has_responses», «total_rating», «summarize», «summarize'ok», «Response'valid», «ratings_add_up_to_at_most_10_each'lemma»])

end LilProof

#print axioms LilProof.«summarizing_never_fails_validation»
