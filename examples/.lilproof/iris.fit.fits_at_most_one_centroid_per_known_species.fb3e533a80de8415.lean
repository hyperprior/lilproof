-- lilproof: checked with Lean 4.36.0
import LilProofHeader2424f53307748052
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

@[ext, grind ext] structure «Flower» where
  «sepal_length» : Rat
  «sepal_width» : Rat
  «petal_length» : Rat
  «petal_width» : Rat
  «species» : List Char
deriving DecidableEq, Inhabited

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

def «species» : List (List Char) :=
  ([(['S', 'e', 't', 'o', 's', 'a'] : List Char), (['V', 'e', 'r', 's', 'i', 'c', 'o', 'l', 'o', 'r'] : List Char), (['V', 'i', 'r', 'g', 'i', 'n', 'i', 'c', 'a'] : List Char)] : List (List Char))

def «features» («f» : «Flower») : «Point» :=
  («Point».mk («Flower».«sepal_length» «f») («Flower».«sepal_width» «f») («Flower».«petal_length» «f») («Flower».«petal_width» «f»))

def «members» («flowers» : List «Flower») («s» : List Char) : List «Point» :=
  (List.map (fun «f'1» => («features» «f'1»)) (List.filter (fun «f'1» => decide ((«Flower».«species» «f'1») = «s»)) «flowers»))

def «mean» («points» : List «Point») : «Point» :=
  (let «n'1» := ((List.length «points» : Nat) : Int); («Point».mk (((0 : Rat) + List.sum (List.map (fun «p'3» => («Point».«sepal_length» «p'3»)) «points»)) / ((«n'1» : Int) : Rat)) (((0 : Rat) + List.sum (List.map (fun «p'5» => («Point».«sepal_width» «p'5»)) «points»)) / ((«n'1» : Int) : Rat)) (((0 : Rat) + List.sum (List.map (fun «p'7» => («Point».«petal_length» «p'7»)) «points»)) / ((«n'1» : Int) : Rat)) (((0 : Rat) + List.sum (List.map (fun «p'9» => («Point».«petal_width» «p'9»)) «points»)) / ((«n'1» : Int) : Rat))))

def «mean'ok» («points» : List «Point») : Bool :=
  (let «n'1» := ((List.length «points» : Nat) : Int); (decide ((((«n'1» : Int) : Rat) ≠ 0) ∧ (((«n'1» : Int) : Rat) ≠ 0) ∧ (((«n'1» : Int) : Rat) ≠ 0) ∧ (((«n'1» : Int) : Rat) ≠ 0))))

def «fit» («flowers» : List «Flower») : List «Centroid» :=
  (List.map (fun «s'1» => («Centroid».mk «s'1» («mean» («members» «flowers» «s'1»)))) (List.filter (fun «s'1» => decide (((List.length («members» «flowers» «s'1») : Nat) : Int) > (0 : Int))) «species»))

def «fit'ok» («flowers» : List «Flower») : Bool :=
  (decide ((List.all «species» (fun «s'2» => decide ((((List.length («members» «flowers» «s'2») : Nat) : Int) > (0 : Int)) → ((«mean'ok» («members» «flowers» «s'2»)) = true)))) = true))

theorem «fits_at_most_one_centroid_per_known_species» : ∀ («flowers» : List «Flower»), (((decide ((«fit'ok» «flowers») = true) && (let «model'1» : List «Centroid» := («fit» «flowers»); true))) = true ∧ (let «model'1» : List «Centroid» := («fit» «flowers»); ((((List.length «model'1» : Nat) : Int) ≤ ((List.length «species» : Nat) : Int)) ∧ ((List.all «model'1» (fun «c'2» => decide ((«Centroid».«species» «c'2») ∈ «species»))) = true)))) := by
  intro «flowers»
  first | grind [«species», «features», «members», «mean», «mean'ok», «fit», «fit'ok»] | (induction «flowers» <;> grind [«species», «features», «members», «mean», «mean'ok», «fit», «fit'ok»])

end LilProof

#print axioms LilProof.«fits_at_most_one_centroid_per_known_species»
