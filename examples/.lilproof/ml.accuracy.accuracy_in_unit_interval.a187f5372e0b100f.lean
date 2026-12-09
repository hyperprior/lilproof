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

def «accuracy» («c» : «Counts») : Rat :=
  (((((«Counts».«tp» «c») : Int) : Rat) + (((«Counts».«tn» «c») : Int) : Rat)) / ((((((«Counts».«tp» «c») : Int) : Rat) + (((«Counts».«fp» «c») : Int) : Rat)) + (((«Counts».«tn» «c») : Int) : Rat)) + (((«Counts».«fn» «c») : Int) : Rat)))

def «accuracy'ok» («c» : «Counts») : Bool :=
  (decide (((((((«Counts».«tp» «c») : Int) : Rat) + (((«Counts».«fp» «c») : Int) : Rat)) + (((«Counts».«tn» «c») : Int) : Rat)) + (((«Counts».«fn» «c») : Int) : Rat)) ≠ 0))

theorem «accuracy_in_unit_interval» : ∀ («c» : «Counts»), (((if ((¬((«is_valid» «c») = true)) ∨ (((((«Counts».«tp» «c») + («Counts».«fp» «c»)) + («Counts».«tn» «c»)) + («Counts».«fn» «c»)) = (0 : Int))) then true else (decide ((«accuracy'ok» «c») = true)))) = true ∧ (if ((¬((«is_valid» «c») = true)) ∨ (((((«Counts».«tp» «c») + («Counts».«fp» «c»)) + («Counts».«tn» «c»)) + («Counts».«fn» «c»)) = (0 : Int))) then True else ((0 : Rat) ≤ («accuracy» «c») ∧ («accuracy» «c») ≤ (1 : Rat)))) := by
  intro «c»
  grind [«is_valid», «accuracy», «accuracy'ok»]

end LilProof

#print axioms LilProof.«accuracy_in_unit_interval»
