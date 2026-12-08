namespace LilProof

def «days_in_month» («year» «month» : Int) : Int :=
  (if («month» = 2) then (if (((«year» % 4) = 0) ∧ (((«year» % 100) ≠ 0) ∨ ((«year» % 400) = 0))) then 29 else 28) else (if ((«month» = 4) ∨ («month» = 6) ∨ («month» = 9) ∨ («month» = 11)) then 30 else 31))

theorem «is_a_real_month_length» : ∀ («year» «month» : Int), ((1 ≤ «month» ∧ «month» ≤ 12) → (28 ≤ («days_in_month» «year» «month») ∧ («days_in_month» «year» «month») ≤ 31)) := by
  intro «year» «month»
  grind [«days_in_month»]

end LilProof

#print axioms LilProof.«is_a_real_month_length»
