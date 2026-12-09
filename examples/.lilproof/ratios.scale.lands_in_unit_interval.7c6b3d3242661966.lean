-- lilproof: checked with Lean 4.36.0
import LilProofHeader818d50c4632bb179
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

def «scale» («x» : Int) («lo» : Int) («hi» : Int) : Rat :=
  ((((«x» : Int) : Rat) - ((«lo» : Int) : Rat)) / (((«hi» : Int) : Rat) - ((«lo» : Int) : Rat)))

def «scale'ok» («x» : Int) («lo» : Int) («hi» : Int) : Bool :=
  (decide ((((«hi» : Int) : Rat) - ((«lo» : Int) : Rat)) ≠ 0))

theorem «lands_in_unit_interval» : ∀ («x» : Int) («lo» : Int) («hi» : Int), (((if («lo» ≥ «hi») then true else (decide ((«scale'ok» «x» «lo» «hi») = true)))) = true ∧ (if («lo» ≥ «hi») then True else ((«lo» ≤ «x» ∧ «x» ≤ «hi») → ((0 : Rat) ≤ («scale» «x» «lo» «hi») ∧ («scale» «x» «lo» «hi») ≤ (1 : Rat))))) := by
  intro «x» «lo» «hi»
  grind [«scale», «scale'ok»]

end LilProof

#print axioms LilProof.«lands_in_unit_interval»
