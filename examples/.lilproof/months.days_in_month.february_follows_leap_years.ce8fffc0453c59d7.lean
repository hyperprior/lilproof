namespace LilProof

def «days_in_month» («year» «month» : Int) : Int :=
  (if («month» = (2 : Int)) then (if (((«year» % (4 : Int)) = (0 : Int)) ∧ (((«year» % (100 : Int)) ≠ (0 : Int)) ∨ ((«year» % (400 : Int)) = (0 : Int)))) then (29 : Int) else (28 : Int)) else (if ((«month» = (4 : Int)) ∨ («month» = (6 : Int)) ∨ («month» = (9 : Int)) ∨ («month» = (11 : Int))) then (30 : Int) else (31 : Int)))

theorem «february_follows_leap_years» : ∀ («year» : Int), (((((«year» % (4 : Int)) = (0 : Int)) ∧ (((«year» % (100 : Int)) ≠ (0 : Int)) ∨ ((«year» % (400 : Int)) = (0 : Int)))) → ((«days_in_month» «year» (2 : Int)) = (29 : Int))) ∧ ((¬(((«year» % (4 : Int)) = (0 : Int)) ∧ (((«year» % (100 : Int)) ≠ (0 : Int)) ∨ ((«year» % (400 : Int)) = (0 : Int))))) → ((«days_in_month» «year» (2 : Int)) = (28 : Int)))) := by
  intro «year»
  grind [«days_in_month»]

end LilProof

#print axioms LilProof.«february_follows_leap_years»
