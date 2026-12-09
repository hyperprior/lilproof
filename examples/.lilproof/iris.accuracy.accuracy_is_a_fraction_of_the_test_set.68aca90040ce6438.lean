-- lilproof: checked with Lean 4.36.0
import LilProofHeader2424f53307748052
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

@[ext, grind ext] structure «Flower» where
  «sepal_length» : Rat
  «sepal_width» : Rat
  «petal_length» : Rat
  «petal_width» : Rat
  «species» : List Char
deriving DecidableEq, Inhabited

def «features» («f» : «Flower») : «Point» :=
  («Point».mk («Flower».«sepal_length» «f») («Flower».«sepal_width» «f») («Flower».«petal_length» «f») («Flower».«petal_width» «f»))

def «distance» («a» : «Point») («b» : «Point») : Rat :=
  ((((((«Point».«sepal_length» «a») - («Point».«sepal_length» «b»)) ^ 2) + (((«Point».«sepal_width» «a») - («Point».«sepal_width» «b»)) ^ 2)) + (((«Point».«petal_length» «a») - («Point».«petal_length» «b»)) ^ 2)) + (((«Point».«petal_width» «a») - («Point».«petal_width» «b»)) ^ 2))

def «nearest_centroid» («x» : «Point») («model» : List «Centroid») : «Centroid» :=
  (let «distances'2» : List Rat := (List.map (fun «c'1» => («distance» «x» («Centroid».«center» «c'1»))) «model»); («lilproof'get» «model» ((List.idxOf ((List.min? «distances'2»).getD (0 : Rat)) «distances'2» : Nat) : Int)))

def «nearest_centroid'ok» («x» : «Point») («model» : List «Centroid») : Bool :=
  (let «distances'3» : List Rat := (List.map (fun «c'2» => («distance» «x» («Centroid».«center» «c'2»))) «model»); (decide (((«distances'3» ≠ []) ∧ (((List.min? «distances'3»).getD (0 : Rat)) ∈ «distances'3»)) ∧ (-((List.length «model» : Nat) : Int) ≤ ((List.idxOf ((List.min? «distances'3»).getD (0 : Rat)) «distances'3» : Nat) : Int) ∧ ((List.idxOf ((List.min? «distances'3»).getD (0 : Rat)) «distances'3» : Nat) : Int) < ((List.length «model» : Nat) : Int)))))

def «predict» («x» : «Point») («model» : List «Centroid») : List Char :=
  («Centroid».«species» («nearest_centroid» «x» «model»))

def «predict'ok» («x» : «Point») («model» : List «Centroid») : Bool :=
  (decide ((«nearest_centroid'ok» «x» «model») = true))

def «accuracy» («model» : List «Centroid») («test» : List «Flower») : Rat :=
  (let «correct'2» : List «Flower» := (List.map (fun «f'1» => «f'1») (List.filter (fun «f'1» => decide ((«predict» («features» «f'1») «model») = («Flower».«species» «f'1»))) «test»)); (((((List.length «correct'2» : Nat) : Int) : Int) : Rat) / ((((List.length «test» : Nat) : Int) : Int) : Rat)))

def «accuracy'ok» («model» : List «Centroid») («test» : List «Flower») : Bool :=
  (decide ((List.all «test» (fun «f'1» => decide ((«predict'ok» («features» «f'1») «model») = true))) = true) && (let «correct'3» : List «Flower» := (List.map (fun «f'2» => «f'2») (List.filter (fun «f'2» => decide ((«predict» («features» «f'2») «model») = («Flower».«species» «f'2»))) «test»)); (decide (((((List.length «test» : Nat) : Int) : Int) : Rat) ≠ 0))))

theorem «accuracy_is_a_fraction_of_the_test_set» : ∀ («model» : List «Centroid») («test» : List «Flower»), (((if ((((List.length «model» : Nat) : Int) = (0 : Int)) ∨ (((List.length «test» : Nat) : Int) = (0 : Int))) then true else (decide ((«accuracy'ok» «model» «test») = true)))) = true ∧ (if ((((List.length «model» : Nat) : Int) = (0 : Int)) ∨ (((List.length «test» : Nat) : Int) = (0 : Int))) then True else ((0 : Rat) ≤ («accuracy» «model» «test») ∧ («accuracy» «model» «test») ≤ (1 : Rat)))) := by
  intro «model» «test»
  first | grind [«features», «distance», «nearest_centroid», «nearest_centroid'ok», «predict», «predict'ok», «accuracy», «accuracy'ok», «lilproof'get», «lilproof'index»] | (induction «model» <;> grind [«features», «distance», «nearest_centroid», «nearest_centroid'ok», «predict», «predict'ok», «accuracy», «accuracy'ok», «lilproof'get», «lilproof'index»]) | (induction «test» <;> grind [«features», «distance», «nearest_centroid», «nearest_centroid'ok», «predict», «predict'ok», «accuracy», «accuracy'ok», «lilproof'get», «lilproof'index»])

end LilProof

#print axioms LilProof.«accuracy_is_a_fraction_of_the_test_set»
