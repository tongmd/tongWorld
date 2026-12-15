import TongWorld.ThreeTest
import TongWorld.ThreeWitness
import TongWorld.SingleRounding

/-! # The first two loss levels for three labels and rank two

The first integral loss is controlled by three linear residues. At the
second level a two-by-two minor gives a test by five quadratic polynomials.
-/

namespace TongWorld.ArithmeticCuts
variable {m d : ℕ} {ε : ℝ}

def linearResidueTest (m d : ℕ) : Prop :=
  m ∣ d ∨ (m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1

/-- Exact realizability of a residual of cost two after clearing d. -/
theorem three_two_iff (hm : 2 ≤ m) (hd : 0 < d) :
    (∃ F K : Matrix (Fin 3) (Fin 3) ℤ, (∑ i, ∑ j, F i j ^ 2) = 2 ∧
      ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K).det = 0) ↔
      quadraticResidueTest m d := by
  constructor
  · rintro ⟨F,K,hF,h⟩
    exact three_necessary hm hd F K hF.le h
  exact three_witness hd

theorem three_linear (hm : 2 ≤ m) (hd : 0 < d)
    (ht : 1 ≤ (d:ℝ)^2 * (ε^2 * 3)) (hl : linearResidueTest m d) :
    CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) m 2 d ε := by
  have he : ((1:ℕ):ℝ) / (d:ℝ)^2 ≤ ε^2 * ((1+2:ℕ):ℝ) := by
    rw [Nat.cast_one,show (1+2:ℕ) = 3 from rfl,Nat.cast_ofNat,div_le_iff₀ (by positivity),
      mul_comm (ε^2*3)]
    exact ht
  rcases hl with h|h
  · exact identity_zero_upper (by decide : 1 ≤ 2) hd h he
  exact identity_signed_upper (by decide : 0 < 1) (by decide : 1 ≤ 2) hm hd h he

theorem three_quadratic (hd : 0 < d) (ht : 2 ≤ (d:ℝ)^2 * (ε^2 * 3))
    (hq : quadraticResidueTest m d) :
    CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) m 2 d ε := by
  obtain ⟨F,K,hF,h⟩ := three_witness hd hq
  apply (three_grid hd).mpr
  refine ⟨F,K,?_,h⟩
  have he := congrArg (Int.cast : ℤ → ℝ) hF
  push_cast at he
  exact he.trans_le ht

theorem three_thresholds (hm : 2 ≤ m)
    (hf : CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) m 2 d ε) :
    1 ≤ (d:ℝ)^2 * (ε^2 * 3) ∧
    (¬ linearResidueTest m d → 2 ≤ (d:ℝ)^2 * (ε^2 * 3)) ∧
    (¬ quadraticResidueTest m d → 3 ≤ (d:ℝ)^2 * (ε^2 * 3)) := by
  have hd := hf.1
  refine ⟨?_,?_,?_⟩
  · have he := identity_integral_lower hm hf
    rw [Fintype.card_fin,Nat.cast_ofNat,Nat.cast_ofNat,div_le_iff₀ (by positivity)] at he
    linarith only [he]
  · intro hl
    obtain ⟨_,A,G,Z,E,hz,ha,h,hE⟩ := hf
    have hgap := identity_double_energy (s := 1) (R := 2) (Fintype.card_fin _) hm hd
      (fun hx => hl (Or.inl hx)) (fun hx => hl (Or.inr (Or.inl hx)))
      (fun hx => hl (Or.inr (Or.inr hx))) A G Z E hz ha h
    rw [identity_energy,Fintype.card_fin,Nat.cast_ofNat] at hE
    rw [Nat.cast_one,mul_one] at hgap
    exact hgap.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
  · intro hq
    obtain ⟨F,K,hF,h⟩ := (three_grid hd).mp hf
    have hgt : 2 < ∑ i, ∑ j, F i j ^ 2 :=
      lt_of_not_ge (fun he => hq (three_necessary hm hd F K he h))
    have h3 : (3:ℤ) ≤ ∑ i, ∑ j, F i j ^ 2 := by omega
    apply le_trans _ hF
    exact_mod_cast h3

/-- A complete decision for each denominator with cleared allowance below three. -/
theorem three_below_three (hm : 2 ≤ m) (hd : 0 < d) (ht : (d:ℝ)^2 * (ε^2 * 3) < 3) :
    CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) m 2 d ε ↔
      (1 ≤ (d:ℝ)^2 * (ε^2 * 3) ∧ linearResidueTest m d) ∨
      (2 ≤ (d:ℝ)^2 * (ε^2 * 3) ∧ quadraticResidueTest m d) := by
  constructor
  · intro hf
    obtain ⟨h1,h2,h3⟩ := three_thresholds hm hf
    by_cases hl : linearResidueTest m d
    · exact Or.inl ⟨h1,hl⟩
    exact Or.inr ⟨h2 hl,Classical.byContradiction (fun h => not_le_of_gt ht (h3 h))⟩
  rintro (⟨h1,hl⟩|⟨h2,hq⟩)
  · exact three_linear hm hd h1 hl
  exact three_quadratic hd h2 hq

end TongWorld.ArithmeticCuts
