namespace LilProof

def «midpoint» («lo» «hi» : Int) : Int :=
  («lo» + ((«hi» - «lo») / (2 : Int)))

theorem «splits_evenly» : ∀ («lo» «hi» : Int), ((«lo» ≤ «hi») → ((0 : Int) ≤ ((«hi» - («midpoint» «lo» «hi»)) - ((«midpoint» «lo» «hi») - «lo»)) ∧ ((«hi» - («midpoint» «lo» «hi»)) - ((«midpoint» «lo» «hi») - «lo»)) ≤ (1 : Int))) := by
  intro «lo» «hi»
  grind [«midpoint»]

end LilProof

#print axioms LilProof.«splits_evenly»
