namespace LilProof

def «midpoint» («lo» «hi» : Int) : Int :=
  («lo» + ((«hi» - «lo») / 2))

theorem «splits_evenly» : ∀ («lo» «hi» : Int), ((«lo» ≤ «hi») → (0 ≤ ((«hi» - («midpoint» «lo» «hi»)) - ((«midpoint» «lo» «hi») - «lo»)) ∧ ((«hi» - («midpoint» «lo» «hi»)) - ((«midpoint» «lo» «hi») - «lo»)) ≤ 1)) := by
  intro «lo» «hi»
  grind [«midpoint»]

end LilProof

#print axioms LilProof.«splits_evenly»
