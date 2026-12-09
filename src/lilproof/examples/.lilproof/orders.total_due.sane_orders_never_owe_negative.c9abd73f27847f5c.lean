-- lilproof: checked with Lean 4.36.0
import LilProofHeaderff559f39e374d0d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

@[ext, grind ext] structure «Order» where
  «quantity» : Int
  «unit_price» : Int
  «coupon» : Option Int
deriving DecidableEq, Inhabited

def «is_sane» («o» : «Order») : Bool :=
  (decide (((«Order».«quantity» «o») ≥ (0 : Int)) ∧ ((«Order».«unit_price» «o») ≥ (0 : Int))))

@[ext, grind ext] structure «Line» where
  «order» : «Order»
  «total» : Int
deriving DecidableEq, Inhabited

def «price» («o» : «Order») : «Line» :=
  (let «total'1» := ((«Order».«quantity» «o») * («Order».«unit_price» «o»)); (let «if'2» : Bool := decide ((«Order».«coupon» «o») ≠ (none : Option Int)); let «total'4» := (if («if'2» = true) then (let «total'3» := (Max.max (0 : Int) («total'1» - (Max.max (0 : Int) (Option.getD («Order».«coupon» «o») 0)))); «total'3») else «total'1»); («Line».mk «o» «total'4»)))

def «price'ok» («o» : «Order») : Bool :=
  (let «total'1» := ((«Order».«quantity» «o») * («Order».«unit_price» «o»)); (let «if'2» : Bool := decide ((«Order».«coupon» «o») ≠ (none : Option Int)); ((if («if'2» = true) then (decide ((«Order».«coupon» «o») ≠ none) && (let «total'3» := (Max.max (0 : Int) («total'1» - (Max.max (0 : Int) (Option.getD («Order».«coupon» «o») 0)))); true)) else true) && (let «total'5» := (if («if'2» = true) then (let «total'4» := (Max.max (0 : Int) («total'1» - (Max.max (0 : Int) (Option.getD («Order».«coupon» «o») 0)))); «total'4») else «total'1»); true))))

def «total_due» («orders» : List «Order») : Int :=
  (List.sum (List.map (fun «o'1» => («Line».«total» («price» «o'1»))) «orders»))

def «total_due'ok» («orders» : List «Order») : Bool :=
  (decide ((List.all «orders» (fun «o'2» => decide ((«price'ok» «o'2») = true))) = true))

theorem «sane_orders_never_owe_negative» : ∀ («orders» : List «Order»), (((decide ((«total_due'ok» «orders») = true))) = true ∧ (((List.all «orders» (fun «o'1» => decide ((«is_sane» «o'1») = true))) = true) → ((«total_due» «orders») ≥ (0 : Int)))) := by
  intro «orders»
  first | grind [«is_sane», «price», «price'ok», «total_due», «total_due'ok»] | (induction «orders» <;> grind [«is_sane», «price», «price'ok», «total_due», «total_due'ok»])

end LilProof

#print axioms LilProof.«sane_orders_never_owe_negative»
