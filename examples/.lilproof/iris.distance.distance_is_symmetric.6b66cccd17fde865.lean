-- lilproof: checked with Lean 4.36.0
import LilProofHeader44fc053b89bba7f4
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

def «distance» («a» : «Point») («b» : «Point») : Rat :=
  ((((((«Point».«sepal_length» «a») - («Point».«sepal_length» «b»)) ^ (2 : Nat)) + (((«Point».«sepal_width» «a») - («Point».«sepal_width» «b»)) ^ (2 : Nat))) + (((«Point».«petal_length» «a») - («Point».«petal_length» «b»)) ^ (2 : Nat))) + (((«Point».«petal_width» «a») - («Point».«petal_width» «b»)) ^ (2 : Nat)))

theorem «distance_is_symmetric» : ∀ («a» : «Point») («b» : «Point»), ((«distance» «a» «b») = («distance» «b» «a»)) := by
  intro «a» «b»
  grind [«distance»]

end LilProof

#print axioms LilProof.«distance_is_symmetric»
