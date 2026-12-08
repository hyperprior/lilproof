namespace LilProof

def «days_in_month» («year» «month» : Int) : Int :=
  (if («month» = 2) then (if (((«year» % 4) = 0) ∧ (((«year» % 100) ≠ 0) ∨ ((«year» % 400) = 0))) then 29 else 28) else (if ((«month» = 4) ∨ («month» = 6) ∨ («month» = 9) ∨ («month» = 11)) then 30 else 31))

theorem «thirty_days_hath_september» : ∀ («year» : Int), (((«days_in_month» «year» 9) = 30) ∧ ((«days_in_month» «year» 4) = 30) ∧ ((«days_in_month» «year» 6) = 30) ∧ ((«days_in_month» «year» 11) = 30)) := by
  intro «year»
  grind [«days_in_month»]

end LilProof

#print axioms LilProof.«thirty_days_hath_september»
