-- lilproof: checked with Lean 4.36.0
import LilProofHeaderd5f1c3693012e4f9
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

@[ext, grind ext] structure «Point» where
  «sepal_length» : Rat
  «sepal_width» : Rat
  «petal_length» : Rat
  «petal_width» : Rat
deriving DecidableEq, Inhabited

def «average» («values» : List Rat) : Rat :=
  (((0 : Rat) + List.sum «values») / ((((List.length «values» : Nat) : Int) : Int) : Rat))

def «average'ok» («values» : List Rat) : Bool :=
  (decide (((((List.length «values» : Nat) : Int) : Int) : Rat) ≠ 0))

def «mean» («points» : List «Point») : «Point» :=
  («Point».mk («average» (List.map (fun «p'1» => («Point».«sepal_length» «p'1»)) «points»)) («average» (List.map (fun «p'2» => («Point».«sepal_width» «p'2»)) «points»)) («average» (List.map (fun «p'3» => («Point».«petal_length» «p'3»)) «points»)) («average» (List.map (fun «p'4» => («Point».«petal_width» «p'4»)) «points»)))

def «mean'ok» («points» : List «Point») : Bool :=
  (decide (((«average'ok» (List.map (fun «p'7» => («Point».«sepal_length» «p'7»)) «points»)) = true) ∧ ((«average'ok» (List.map (fun «p'10» => («Point».«sepal_width» «p'10»)) «points»)) = true) ∧ ((«average'ok» (List.map (fun «p'13» => («Point».«petal_length» «p'13»)) «points»)) = true) ∧ ((«average'ok» (List.map (fun «p'16» => («Point».«petal_width» «p'16»)) «points»)) = true)))

theorem «an_average_is_between_the_extremes'lemma» : ∀ («values» : List Rat), (((if (((List.length «values» : Nat) : Int) = (0 : Int)) then true else (decide ((«values» ≠ []) ∧ (((«average'ok» «values») = true) ∧ ((((List.min? «values»).getD (0 : Rat)) ≤ («average» «values»)) → («values» ≠ []))))))) = true ∧ (if (((List.length «values» : Nat) : Int) = (0 : Int)) then True else (((List.min? «values»).getD (0 : Rat)) ≤ («average» «values») ∧ («average» «values») ≤ ((List.max? «values»).getD (0 : Rat))))) := by
  intro «values»
  first | grind [«average», «average'ok», «mean», «mean'ok»] | (induction «values» <;> grind [«average», «average'ok», «mean», «mean'ok»])

theorem «a_centroid_is_within_its_points» : ∀ («points» : List «Point»), (((if (((List.length «points» : Nat) : Int) = (0 : Int)) then true else (decide ((«mean'ok» «points») = true) && (let «c'1» : «Point» := («mean» «points»); ((decide (((List.map (fun «p'39» => («Point».«sepal_length» «p'39»)) «points») ≠ []) ∧ ((((List.min? (List.map (fun «p'34» => («Point».«sepal_length» «p'34»)) «points»)).getD (0 : Rat)) ≤ («Point».«sepal_length» «c'1»)) → ((List.map (fun «p'37» => («Point».«sepal_length» «p'37»)) «points») ≠ [])))) && (!(decide (((List.min? (List.map (fun «p'32» => («Point».«sepal_length» «p'32»)) «points»)).getD (0 : Rat)) ≤ («Point».«sepal_length» «c'1») ∧ («Point».«sepal_length» «c'1») ≤ ((List.max? (List.map (fun «p'33» => («Point».«sepal_length» «p'33»)) «points»)).getD (0 : Rat)))) || ((decide (((List.map (fun «p'31» => («Point».«sepal_width» «p'31»)) «points») ≠ []) ∧ ((((List.min? (List.map (fun «p'26» => («Point».«sepal_width» «p'26»)) «points»)).getD (0 : Rat)) ≤ («Point».«sepal_width» «c'1»)) → ((List.map (fun «p'29» => («Point».«sepal_width» «p'29»)) «points») ≠ [])))) && (!(decide (((List.min? (List.map (fun «p'24» => («Point».«sepal_width» «p'24»)) «points»)).getD (0 : Rat)) ≤ («Point».«sepal_width» «c'1») ∧ («Point».«sepal_width» «c'1») ≤ ((List.max? (List.map (fun «p'25» => («Point».«sepal_width» «p'25»)) «points»)).getD (0 : Rat)))) || ((decide (((List.map (fun «p'23» => («Point».«petal_length» «p'23»)) «points») ≠ []) ∧ ((((List.min? (List.map (fun «p'18» => («Point».«petal_length» «p'18»)) «points»)).getD (0 : Rat)) ≤ («Point».«petal_length» «c'1»)) → ((List.map (fun «p'21» => («Point».«petal_length» «p'21»)) «points») ≠ [])))) && (!(decide (((List.min? (List.map (fun «p'16» => («Point».«petal_length» «p'16»)) «points»)).getD (0 : Rat)) ≤ («Point».«petal_length» «c'1») ∧ («Point».«petal_length» «c'1») ≤ ((List.max? (List.map (fun «p'17» => («Point».«petal_length» «p'17»)) «points»)).getD (0 : Rat)))) || (decide (((List.map (fun «p'15» => («Point».«petal_width» «p'15»)) «points») ≠ []) ∧ ((((List.min? (List.map (fun «p'10» => («Point».«petal_width» «p'10»)) «points»)).getD (0 : Rat)) ≤ («Point».«petal_width» «c'1»)) → ((List.map (fun «p'13» => («Point».«petal_width» «p'13»)) «points») ≠ [])))))))))))))) = true ∧ (if (((List.length «points» : Nat) : Int) = (0 : Int)) then True else (let «c'1» : «Point» := («mean» «points»); ((((List.min? (List.map (fun «p'2» => («Point».«sepal_length» «p'2»)) «points»)).getD (0 : Rat)) ≤ («Point».«sepal_length» «c'1») ∧ («Point».«sepal_length» «c'1») ≤ ((List.max? (List.map (fun «p'3» => («Point».«sepal_length» «p'3»)) «points»)).getD (0 : Rat))) ∧ (((List.min? (List.map (fun «p'4» => («Point».«sepal_width» «p'4»)) «points»)).getD (0 : Rat)) ≤ («Point».«sepal_width» «c'1») ∧ («Point».«sepal_width» «c'1») ≤ ((List.max? (List.map (fun «p'5» => («Point».«sepal_width» «p'5»)) «points»)).getD (0 : Rat))) ∧ (((List.min? (List.map (fun «p'6» => («Point».«petal_length» «p'6»)) «points»)).getD (0 : Rat)) ≤ («Point».«petal_length» «c'1») ∧ («Point».«petal_length» «c'1») ≤ ((List.max? (List.map (fun «p'7» => («Point».«petal_length» «p'7»)) «points»)).getD (0 : Rat))) ∧ (((List.min? (List.map (fun «p'8» => («Point».«petal_width» «p'8»)) «points»)).getD (0 : Rat)) ≤ («Point».«petal_width» «c'1») ∧ («Point».«petal_width» «c'1») ≤ ((List.max? (List.map (fun «p'9» => («Point».«petal_width» «p'9»)) «points»)).getD (0 : Rat))))))) := by
  intro «points»
  first | grind [«average», «average'ok», «mean», «mean'ok», «an_average_is_between_the_extremes'lemma»] | (induction «points» <;> grind [«average», «average'ok», «mean», «mean'ok», «an_average_is_between_the_extremes'lemma»])

end LilProof

#print axioms LilProof.«a_centroid_is_within_its_points»
