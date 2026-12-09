-- lilproof: checked with Lean 4.36.0
import LilProofHeadere9cb91cb75f1d9d0
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

@[ext, grind ext] structure «Counts» where
  «tp» : Int
  «fp» : Int
  «tn» : Int
  «fn» : Int
deriving DecidableEq, Inhabited

def «is_valid» («c» : «Counts») : Bool :=
  (decide (((«Counts».«tp» «c») ≥ (0 : Int)) ∧ ((«Counts».«fp» «c») ≥ (0 : Int)) ∧ ((«Counts».«tn» «c») ≥ (0 : Int)) ∧ ((«Counts».«fn» «c») ≥ (0 : Int))))

def «precision» («c» : «Counts») : Rat :=
  ((((«Counts».«tp» «c») : Int) : Rat) / ((((«Counts».«tp» «c») : Int) : Rat) + (((«Counts».«fp» «c») : Int) : Rat)))

def «precision'ok» («c» : «Counts») : Bool :=
  (decide (((((«Counts».«tp» «c») : Int) : Rat) + (((«Counts».«fp» «c») : Int) : Rat)) ≠ 0))

theorem «precision_in_unit_interval» : ∀ («c» : «Counts»), (((if ((¬((«is_valid» «c») = true)) ∨ (((«Counts».«tp» «c») + («Counts».«fp» «c»)) = (0 : Int))) then true else (decide ((«precision'ok» «c») = true)))) = true ∧ (if ((¬((«is_valid» «c») = true)) ∨ (((«Counts».«tp» «c») + («Counts».«fp» «c»)) = (0 : Int))) then True else ((0 : Rat) ≤ («precision» «c») ∧ («precision» «c») ≤ (1 : Rat)))) := by
  intro «c»
  grind [«is_valid», «precision», «precision'ok»]

end LilProof

#print axioms LilProof.«precision_in_unit_interval»
