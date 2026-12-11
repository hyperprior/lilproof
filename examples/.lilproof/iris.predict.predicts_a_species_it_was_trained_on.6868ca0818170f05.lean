-- lilproof: checked with Lean 4.36.0
import LilProofHeaderbdc9ddb9dacdf875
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

@[ext, grind ext] structure «Centroid» where
  «species» : List Char
  «center» : «Point»
deriving DecidableEq, Inhabited

def «distance» («a» : «Point») («b» : «Point») : Rat :=
  ((((((«Point».«sepal_length» «a») - («Point».«sepal_length» «b»)) ^ (2 : Nat)) + (((«Point».«sepal_width» «a») - («Point».«sepal_width» «b»)) ^ (2 : Nat))) + (((«Point».«petal_length» «a») - («Point».«petal_length» «b»)) ^ (2 : Nat))) + (((«Point».«petal_width» «a») - («Point».«petal_width» «b»)) ^ (2 : Nat)))

def «nearest_centroid» («x» : «Point») («model» : List «Centroid») : «Centroid» :=
  (let «distances'2» : List Rat := (List.map (fun «c'1» => («distance» «x» («Centroid».«center» «c'1»))) «model»); («lilproof'get» «model» ((List.idxOf ((List.min? «distances'2»).getD (0 : Rat)) «distances'2» : Nat) : Int)))

def «nearest_centroid'ok» («x» : «Point») («model» : List «Centroid») : Bool :=
  (let «distances'3» : List Rat := (List.map (fun «c'2» => («distance» «x» («Centroid».«center» «c'2»))) «model»); (decide (((«distances'3» ≠ []) ∧ (((List.min? «distances'3»).getD (0 : Rat)) ∈ «distances'3»)) ∧ (-((List.length «model» : Nat) : Int) ≤ ((List.idxOf ((List.min? «distances'3»).getD (0 : Rat)) «distances'3» : Nat) : Int) ∧ ((List.idxOf ((List.min? «distances'3»).getD (0 : Rat)) «distances'3» : Nat) : Int) < ((List.length «model» : Nat) : Int)))))

def «predict» («x» : «Point») («model» : List «Centroid») : List Char :=
  («Centroid».«species» («nearest_centroid» «x» «model»))

def «predict'ok» («x» : «Point») («model» : List «Centroid») : Bool :=
  (decide ((«nearest_centroid'ok» «x» «model») = true))

theorem «predicts_a_species_it_was_trained_on» : ∀ («x» : «Point») («model» : List «Centroid»), (((if (((List.length «model» : Nat) : Int) = (0 : Int)) then true else (decide ((«predict'ok» «x» «model») = true)))) = true ∧ (if (((List.length «model» : Nat) : Int) = (0 : Int)) then True else ((«predict» «x» «model») ∈ (List.map (fun «c'1» => («Centroid».«species» «c'1»)) «model»)))) := by
  intro «x» «model»
  first | grind [«distance», «nearest_centroid», «nearest_centroid'ok», «predict», «predict'ok», «lilproof'get», «lilproof'index»] | (induction «model» <;> grind [«distance», «nearest_centroid», «nearest_centroid'ok», «predict», «predict'ok», «lilproof'get», «lilproof'index»])

end LilProof

#print axioms LilProof.«predicts_a_species_it_was_trained_on»
