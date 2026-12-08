namespace LilProof

def «days_in_month» («year» «month» : Int) : Int :=
  (if («month» = 2) then (if (((«year» % 4) = 0) ∧ (((«year» % 100) ≠ 0) ∨ ((«year» % 400) = 0))) then 29 else 28) else (if ((«month» = 4) ∨ («month» = 6) ∨ («month» = 9) ∨ («month» = 11)) then 30 else 31))

theorem «february_follows_leap_years» : ∀ («year» : Int), (((((«year» % 4) = 0) ∧ (((«year» % 100) ≠ 0) ∨ ((«year» % 400) = 0))) → ((«days_in_month» «year» 2) = 29)) ∧ ((¬(((«year» % 4) = 0) ∧ (((«year» % 100) ≠ 0) ∨ ((«year» % 400) = 0)))) → ((«days_in_month» «year» 2) = 28))) := by
  intro «year»
  grind [«days_in_month»]

end LilProof

#print axioms LilProof.«february_follows_leap_years»
