-- lilproof: checked with Lean 4.36.0
import LilProofHeaderf2ea21a2d82e5795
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

theorem «coupons_only_lower_the_price» : ∀ («o» : «Order»), (((let «plain'1» : «Order» := («Order».mk («Order».«quantity» «o») («Order».«unit_price» «o») (none : Option Int)); (decide (((«price'ok» «o») = true) ∧ ((«price'ok» «plain'1») = true))))) = true ∧ (let «plain'1» : «Order» := («Order».mk («Order».«quantity» «o») («Order».«unit_price» «o») (none : Option Int)); (((«is_sane» «o») = true) → ((«Line».«total» («price» «o»)) ≤ («Line».«total» («price» «plain'1»)))))) := by
  intro «o»
  grind [«is_sane», «price», «price'ok»]

end LilProof

#print axioms LilProof.«coupons_only_lower_the_price»
