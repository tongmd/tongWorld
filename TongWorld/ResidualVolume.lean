import TongWorld.ArithmeticVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A determinant bound for the error itself

If an error matrix has a minor of order at least N - 1 and determinant
at least 1/d in absolute value, its Frobenius norm puts a second lower
bound on the denominator. This estimate is independent of the modulus.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {s d : ℕ} {ε : ℝ}

private theorem sub_energy (r : Fin s ↪ I) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (r i) ≤ ∑ i, f i := by
  rw [← Finset.sum_image (f := f) r.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hf x

private theorem rescale_energy (hs : 0 < s) :
    ε^2 * ((s:ℝ) + 1) ≤ (s:ℝ) * (ε * Real.exp (1 / (2*s)))^2 := by
  have hs' : (0:ℝ) < s := by positivity
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (s:ℝ))) hs'.le
  rw [mul_add, mul_one_div_cancel hs'.ne', mul_one, add_comm] at h
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show (1:ℝ) / (2*s) + 1 / (2*s) = 1 / s by ring]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg ε)).trans_eq (by ring)

/-- No loss depending on N or on the modulus in the additive remainder. -/
theorem residual_log_bound (hN : 2 ≤ Fintype.card I) (hd : 0 < d)
    (he : 0 < ε) (hu : ε ≤ 1) (E : Matrix I I ℝ)
    (hE : ∑ i, ∑ j, (E i j)^2 ≤ ε^2 * Fintype.card I)
    (hs : Fintype.card I ≤ s + 1) (r c : Fin s ↪ I)
    (hdv : 1 ≤ (d:ℝ) * |(E.submatrix r c).det|) :
    ((Fintype.card I:ℝ) - 1) * Real.log ε⁻¹ - 1/2 ≤ Real.log d := by
  have hp : 0 < s := by omega
  have hsr : (Fintype.card I:ℝ) ≤ s + 1 := by exact_mod_cast hs
  have hsmall : (∑ i, ∑ j, (E (r i) (c j))^2) ≤ ∑ i, ∑ j, (E i j)^2 :=
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      sub_energy c (fun j => (E (r i) j)^2) (fun _ => sq_nonneg _))).trans
        (sub_energy r (fun i => ∑ j, (E i j)^2)
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  let u := ε * Real.exp (1 / (2*s))
  have hu' : 0 < u := by unfold u; positivity
  have hv : |(E.submatrix r c).det| ≤ u^s := by
    have h := det_le_frobenius (E.submatrix r c) hu' (by
      rw [Fintype.card_fin]
      exact hsmall.trans (hE.trans ((mul_le_mul_of_nonneg_left hsr (sq_nonneg ε)).trans
        (rescale_energy hp))))
    rwa [Fintype.card_fin] at h
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 1)
    (hdv.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg d)))
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  unfold u at hlog
  rw [Real.log_mul he.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
    show (s:ℝ) * (1 / (2*s)) = 1/2 by field_simp; ring] at hlog
  have ht := mul_le_mul_of_nonneg_right (show (Fintype.card I:ℝ) - 1 ≤ s by linarith)
    (Real.log_nonneg (one_le_inv₀ he |>.mpr hu))
  rw [Real.log_inv] at ht ⊢
  linarith only [ht,hlog]

end
end TongWorld.ArithmeticCuts
