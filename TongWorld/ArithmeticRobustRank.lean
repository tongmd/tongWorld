import TongWorld.ArithmeticMinor
import TongWorld.ArithmeticRank
import TongWorld.ArithmeticVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rank with a bounded denominator, a norm error and a divisible error

This is the square identity-block argument of *Arithmetic tensor geometry*,
§2, "Rank under a norm error and a divisible error". We use natural logs,
an arbitrary integer modulus m > 1 and a positive common denominator d.
Taking m = 2^q and d = 2^b gives the dyadic estimate.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

private theorem log_rank_transfer {m d s R : ℕ} {L u : ℝ}
    (hm : 1 < m) (hd : 0 < d) (hu : 1 ≤ u) (hn : 0 ≤ L) (hs : L ≤ s)
    (h : (m : ℝ)^(s-R) ≤ u^s * (d : ℝ)^R) :
    L * (Real.log m - Real.log u) / (Real.log m + Real.log d) ≤ R := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm0 := zero_lt_one.trans hm'
  have hd0 := zero_lt_one.trans_le hd'
  have hl := Real.log_pos hm'
  have hdlog := Real.log_nonneg hd'
  rw [div_le_iff₀ (by positivity : 0 < Real.log m + Real.log d)]
  have ht := Real.log_le_log (pow_pos hm0 _) h
  rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hu) _).ne' (pow_pos hd0 _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow] at ht
  have hc : (s : ℝ) - R ≤ ((s - R : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show s ≤ s - R + R by omega)
  by_cases hp : Real.log u ≤ Real.log m
  · have hx := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hp)
    linarith [mul_le_mul_of_nonneg_right hc hl.le]
  · exact (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (le_of_not_ge hp))).trans
      (by positivity)

theorem robust_identity_rank {I : Type*} [Fintype I] [DecidableEq I]
    {m d : ℕ} (hm : 1 < m) (hd : 0 < d)
    (A G : Matrix I I ℤ) (E : Matrix I I ℝ)
    (h : ∀ i j, (A i j : ℝ) / d + (m : ℝ) * G i j + E i j = (1 : Matrix I I ℝ) i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : ε < 1)
    (hE : ∑ i, ∑ j, (E i j)^2 ≤ ε^2 * Fintype.card I) :
    (1 - ε^2) * Fintype.card I * (Real.log m - Real.log (1 + ε / Real.sqrt (1 - ε^2))) /
      (Real.log m + Real.log d) ≤ (((Int.castRingHom ℝ).mapMatrix A).rank : ℝ) := by
  let B : Matrix I I ℝ := Matrix.of fun i j => (A i j : ℝ) / d + (m : ℝ) * G i j
  have hb : B + E = 1 := by ext i j; exact h i j
  have hk := card_le_rank_add_error_sq B E hb
  have hδ : 0 < 1 - ε^2 := by nlinarith
  have hs : (1 - ε^2) * Fintype.card I ≤ (B.rank : ℝ) := by linarith
  let t := ε / Real.sqrt (1 - ε^2)
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨r,c,hdet⟩ := exists_rank_minor B
  have herr : ∑ i, ∑ j, (E i j)^2 ≤ Fintype.card (Fin B.rank) * t^2 := by
    rw [Fintype.card_fin]
    refine hE.trans ?_
    calc
      ε^2 * (Fintype.card I : ℝ) = ((1 - ε^2) * Fintype.card I) * t^2 := by
        rw [show t^2 = ε^2 / (1 - ε^2) by unfold t; rw [div_pow, Real.sq_sqrt hδ.le]]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have hupper := minor_volume r c B E hb ht herr
  have hlower := arithmetic_submatrix_bound hm hd A G B (fun _ _ => rfl) r c hdet
  rw [Fintype.card_fin] at hupper hlower
  exact log_rank_transfer hm hd (le_add_of_nonneg_right ht) (by positivity) hs
    (hlower.trans (mul_le_mul_of_nonneg_right hupper (by positivity)))

end
end TongWorld.ArithmeticCuts
