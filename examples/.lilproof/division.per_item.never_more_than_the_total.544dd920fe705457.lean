-- lilproof: checked with Lean 4.36.0
import LilProofHeader60e6621dc340ecf7
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «per_item» («total» : Int) («count» : Int) : Int :=
  (Int.fdiv «total» «count»)

def «per_item'ok» («total» : Int) («count» : Int) : Bool :=
  (decide («count» ≠ 0))

theorem «never_more_than_the_total» : ∀ («total» : Int) («count» : Int), ((((decide (¬((«total» ≥ (0 : Int)) ∧ («count» > (0 : Int))))) || (decide ((«per_item'ok» «total» «count») = true)))) = true ∧ ((¬((«total» ≥ (0 : Int)) ∧ («count» > (0 : Int)))) ∨ ((«per_item» «total» «count») ≤ «total»))) := by
  intro «total» «count»
  grind [«per_item», «per_item'ok»]

end LilProof

#print axioms LilProof.«never_more_than_the_total»
