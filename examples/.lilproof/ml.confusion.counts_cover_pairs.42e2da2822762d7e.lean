-- lilproof: checked with Lean 4.36.0
import LilProofHeaderf2ea21a2d82e5795
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace LilProof

@[ext, grind ext] structure «Counts» where
  «tp» : Int
  «fp» : Int
  «tn» : Int
  «fn» : Int
deriving DecidableEq, Inhabited

def «confusion» («pairs» : List ((Int × Int))) : «Counts» :=
  («Counts».mk ((List.length (List.map (fun «p'4» => «p'4») (List.filter (fun «p'4» => decide ((let «x'5» := «p'4»; let «y'6» := ((1 : Int), (1 : Int)); («x'5».1 = «y'6».1 ∧ «x'5».2 = «y'6».2)))) «pairs»)) : Nat) : Int) ((List.length (List.map (fun «p'10» => «p'10») (List.filter (fun «p'10» => decide ((let «x'11» := «p'10»; let «y'12» := ((1 : Int), (0 : Int)); («x'11».1 = «y'12».1 ∧ «x'11».2 = «y'12».2)))) «pairs»)) : Nat) : Int) ((List.length (List.map (fun «p'16» => «p'16») (List.filter (fun «p'16» => decide ((let «x'17» := «p'16»; let «y'18» := ((0 : Int), (0 : Int)); («x'17».1 = «y'18».1 ∧ «x'17».2 = «y'18».2)))) «pairs»)) : Nat) : Int) ((List.length (List.map (fun «p'22» => «p'22») (List.filter (fun «p'22» => decide ((let «x'23» := «p'22»; let «y'24» := ((0 : Int), (1 : Int)); («x'23».1 = «y'24».1 ∧ «x'23».2 = «y'24».2)))) «pairs»)) : Nat) : Int))

theorem «counts_cover_pairs» : ∀ («pairs» : List ((Int × Int))), (((let «c'1» : «Counts» := («confusion» «pairs»); (let «binary'8» : Bool := decide ((List.all «pairs» (fun «p'3» => decide (((let «x'4» := «p'3».1; let «t'5» := ((0 : Int), (1 : Int)); («x'4» = «t'5».1 ∨ «x'4» = «t'5».2))) ∧ ((let «x'6» := «p'3».2; let «t'7» := ((0 : Int), (1 : Int)); («x'6» = «t'7».1 ∨ «x'6» = «t'7».2)))))) = true); true))) = true ∧ (let «c'1» : «Counts» := («confusion» «pairs»); (let «binary'7» : Bool := decide ((List.all «pairs» (fun «p'2» => decide (((let «x'3» := «p'2».1; let «t'4» := ((0 : Int), (1 : Int)); («x'3» = «t'4».1 ∨ «x'3» = «t'4».2))) ∧ ((let «x'5» := «p'2».2; let «t'6» := ((0 : Int), (1 : Int)); («x'5» = «t'6».1 ∨ «x'5» = «t'6».2)))))) = true); ((«binary'7» = true) → (((((«Counts».«tp» «c'1») + («Counts».«fp» «c'1»)) + («Counts».«tn» «c'1»)) + («Counts».«fn» «c'1»)) = ((List.length «pairs» : Nat) : Int)))))) := by
  intro «pairs»
  first | grind [«confusion»] | (induction «pairs» <;> grind [«confusion»])

end LilProof

#print axioms LilProof.«counts_cover_pairs»
