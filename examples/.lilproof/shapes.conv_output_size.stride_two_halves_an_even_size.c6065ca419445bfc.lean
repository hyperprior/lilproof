-- lilproof: checked with Lean 4.36.0
import LilProofHeader44fc053b89bba7f4
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «conv_output_size» («n» : Int) («kernel» : Int) («stride» : Int) («padding» : Int) : Int :=
  ((Int.fdiv ((«n» + ((2 : Int) * «padding»)) - «kernel») «stride») + (1 : Int))

def «conv_output_size'ok» («n» : Int) («kernel» : Int) («stride» : Int) («padding» : Int) : Bool :=
  (decide («stride» ≠ 0))

theorem «stride_two_halves_an_even_size» : ∀ («n» : Int), (((if ((«n» < (2 : Int)) ∨ ((«n» % (2 : Int)) ≠ (0 : Int))) then true else (decide ((«conv_output_size'ok» «n» (3 : Int) (2 : Int) (1 : Int)) = true)))) = true ∧ (if ((«n» < (2 : Int)) ∨ ((«n» % (2 : Int)) ≠ (0 : Int))) then True else ((«conv_output_size» «n» (3 : Int) (2 : Int) (1 : Int)) = («n» / (2 : Int))))) := by
  intro «n»
  grind [«conv_output_size», «conv_output_size'ok»]

end LilProof

#print axioms LilProof.«stride_two_halves_an_even_size»
