import TongWorld.ArithmeticVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A determinant bound for the error itself

If an error matrix has a minor of order at least N - R and determinant
at least 1/d^R in absolute value, its Frobenius norm puts a second lower
bound on the denominator. This estimate is independent of the modulus.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {s d R : ℕ} {ε : ℝ}

private theorem sub_energy (r : Fin s ↪ I) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (r i) ≤ ∑ i, f i := by
  rw [← Finset.sum_image (f := f) r.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hf x

private theorem rescale_energy (hs : 0 < s) :
    ε^2 * ((s:ℝ) + R) ≤ (s:ℝ) * (ε * Real.exp ((R:ℝ) / (2*s)))^2 := by
  have hs' : (0:ℝ) < s := by positivity
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((R:ℝ) / s)) hs'.le
  rw [mul_add, mul_div_cancel₀ _ hs'.ne', mul_one, add_comm] at h
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show (R:ℝ) / (2*s) + R / (2*s) = R / s by ring]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg ε)).trans_eq (by ring)

/-- No loss depending on N or on the modulus in the additive remainder. -/
theorem rank_residual_log_bound (hd : 0 < d)
    (he : 0 < ε) (hu : ε ≤ 1) (E : Matrix I I ℝ)
    (hE : ∑ i, ∑ j, (E i j)^2 ≤ ε^2 * Fintype.card I)
    (hs : Fintype.card I ≤ s + R) (r c : Fin s ↪ I)
    (hdv : 1 ≤ (d:ℝ)^R * |(E.submatrix r c).det|) :
    ((Fintype.card I:ℝ) - R) * Real.log ε⁻¹ - R/2 ≤ R * Real.log d := by
  have hl := Real.log_nonneg (one_le_inv₀ he |>.mpr hu)
  by_cases hp : 0 < s
  swap
  · have hn : (Fintype.card I:ℝ) ≤ R := by exact_mod_cast (show Fintype.card I ≤ R by omega)
    have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    exact (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hn) hl).trans (by positivity))).trans (by positivity)
  have hsr : (Fintype.card I:ℝ) ≤ s + R := by exact_mod_cast hs
  have hsmall : (∑ i, ∑ j, (E (r i) (c j))^2) ≤ ∑ i, ∑ j, (E i j)^2 :=
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      sub_energy c (fun j => (E (r i) j)^2) (fun _ => sq_nonneg _))).trans
        (sub_energy r (fun i => ∑ j, (E i j)^2)
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  let u := ε * Real.exp ((R:ℝ) / (2*s))
  have hu' : 0 < u := by unfold u; positivity
  have hv : |(E.submatrix r c).det| ≤ u^s := by
    have h := det_le_frobenius (E.submatrix r c) hu' (by
      rw [Fintype.card_fin]
      exact hsmall.trans (hE.trans ((mul_le_mul_of_nonneg_left hsr (sq_nonneg ε)).trans
        (rescale_energy hp))))
    rwa [Fintype.card_fin] at h
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 1)
    (hdv.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  unfold u at hlog
  rw [Real.log_mul he.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
    show (s:ℝ) * ((R:ℝ) / (2*s)) = R/2 by field_simp; ring] at hlog
  have ht := mul_le_mul_of_nonneg_right (show (Fintype.card I:ℝ) - R ≤ s by linarith)
    hl
  rw [Real.log_inv] at ht ⊢
  linarith only [ht,hlog]

/-- No loss depending on N or on the modulus in the additive remainder. -/
theorem residual_log_bound (_hN : 2 ≤ Fintype.card I) (hd : 0 < d)
    (he : 0 < ε) (hu : ε ≤ 1) (E : Matrix I I ℝ)
    (hE : ∑ i, ∑ j, (E i j)^2 ≤ ε^2 * Fintype.card I)
    (hs : Fintype.card I ≤ s + 1) (r c : Fin s ↪ I)
    (hdv : 1 ≤ (d:ℝ) * |(E.submatrix r c).det|) :
    ((Fintype.card I:ℝ) - 1) * Real.log ε⁻¹ - 1/2 ≤ Real.log d := by
  simpa only [Nat.cast_one, one_mul] using
    rank_residual_log_bound hd he hu E hE hs r c (by simpa only [pow_one] using hdv)

end
end TongWorld.ArithmeticCuts
