-- lilproof: checked with Lean 4.36.0
import LilProofHeaderbdc9ddb9dacdf875
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «conv_output_size» («n» : Int) («kernel» : Int) («stride» : Int) («padding» : Int) : Int :=
  ((Int.fdiv ((«n» + ((2 : Int) * «padding»)) - «kernel») «stride») + (1 : Int))

def «conv_output_size'ok» («n» : Int) («kernel» : Int) («stride» : Int) («padding» : Int) : Bool :=
  (decide («stride» ≠ 0))

theorem «same_padding_keeps_the_size» : ∀ («n» : Int) («kernel» : Int), (((if ((«n» < (1 : Int)) ∨ («kernel» < (1 : Int)) ∨ ((«kernel» % (2 : Int)) = (0 : Int))) then true else (decide ((«conv_output_size'ok» «n» «kernel» (1 : Int) ((«kernel» - (1 : Int)) / (2 : Int))) = true)))) = true ∧ (if ((«n» < (1 : Int)) ∨ («kernel» < (1 : Int)) ∨ ((«kernel» % (2 : Int)) = (0 : Int))) then True else ((«conv_output_size» «n» «kernel» (1 : Int) ((«kernel» - (1 : Int)) / (2 : Int))) = «n»))) := by
  intro «n» «kernel»
  grind [«conv_output_size», «conv_output_size'ok»]

end LilProof

#print axioms LilProof.«same_padding_keeps_the_size»
