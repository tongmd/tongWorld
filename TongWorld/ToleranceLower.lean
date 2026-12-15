import TongWorld.ResidualMinor
import TongWorld.ResidualVolume
import TongWorld.CyclicPrecision

/-!
# A precision obstruction at arbitrarily small positive tolerances

On a low-energy Latin slice the integral matrix congruent to the identity
has full rank. Removing the product leaves a high-rank residual. Its
volume controls the denominator even when the modulus is fixed.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

variable {m d : ℕ} {ε : ℝ}

theorem rank_one_tolerance_lower {I : Type*} [Fintype I] [DecidableEq I]
    {P : I → I → I → Prop} (hN : 2 ≤ Fintype.card I) (hp : Latin P)
    (hm : 1 < m) (hd : 0 < d)
    (a b c : I → ℝ) (A G : I → I → I → ℤ) (E : I → I → I → ℝ)
    (ha : ∀ i j k, a i * b j * c k = (A i j k : ℝ) / d)
    (h : ∀ i j k, a i * b j * c k + (m:ℝ) * G i j k + E i j k =
      if P i j k then 1 else 0)
    (he : 0 < ε) (hu : ε ≤ 1)
    (hE : ∑ i, ∑ j, ∑ k, (E i j k)^2 ≤ ε^2 * (Fintype.card I : ℝ)^2) :
    ((Fintype.card I:ℝ) - 1) * Real.log ε⁻¹ - 1/2 ≤ Real.log d := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j, hj⟩ : ∃ j, ∑ i, ∑ k, (E i j k)^2 ≤ ε^2 * Fintype.card I := by
    by_contra! hn
    have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hn j
    rw [Finset.sum_comm (f := fun i j => ∑ k, (E i j k)^2)] at hE
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    linarith
  obtain ⟨σ,hσ⟩ := hp.slice j
  let U : Matrix I I ℤ := Matrix.of fun i k => A i j (σ k)
  let V : Matrix I I ℤ := Matrix.of fun i k => G i j (σ k)
  let W : Matrix I I ℝ := Matrix.of fun i k => E i j (σ k)
  let Z : Matrix I I ℝ := Matrix.of fun i k => a i * b j * c (σ k)
  have hw : ∑ i, ∑ k, (W i k)^2 ≤ ε^2 * Fintype.card I :=
    (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun k => (E i j k)^2)).le.trans hj
  have hz : Z.rank ≤ 1 := by
    let L : Matrix I Unit ℝ := Matrix.of fun i _ => a i * b j
    let R : Matrix Unit I ℝ := Matrix.of fun _ k => c (σ k)
    have hf : Z = L * R := by ext i k; simp [L,R,Z,Matrix.mul_apply]
    rw [hf]
    simpa using (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width _)
  obtain ⟨s,hs,r,c',hv⟩ := residual_minor hm hd U V Z W (fun i k => ha i j (σ k)) hz (by
    ext i k
    simpa [Z,V,W,Matrix.one_apply,hσ] using h i j (σ k))
  exact residual_log_bound hN hd he hu W hw hs r c' hv

/-- A feasible output must pay for whichever is larger, the modulus or
the reciprocal error tolerance. There is no coprimality hypothesis. -/
theorem cyclic_two_scale_lower {N : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1/3) (hf : CyclicFeasible N m d ε) :
    ((1 - ε^2) * N - 1) * Real.log (max (m:ℝ) ε⁻¹) - N * Real.log 2 ≤ Real.log d := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨hd,a,b,c,A,G,E,ha,h,hE⟩ := hf
  have h' (i j k : Fin N) :
      a i * b j * c k + (m:ℝ) * G i j k + E i j k =
        @ite ℝ (cyclicDecoder i j = k) (Classical.propDecidable _) 1 0 := by
    rw [h]
    by_cases hh : cyclicDecoder i j = k <;> simp [hh]
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 1/2 ≤ Real.log 2 := by
    have h0 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h0
    linarith
  rcases le_total ε⁻¹ (m:ℝ) with hm' | he'
  · rw [max_eq_left hm']
    have hr := rank_one_precision_lower (cyclicDecoder_latin N) hm hd a b c A G E ha h'
      he.le (by linarith) (by simpa only [Fintype.card_fin] using hE)
    rw [Fintype.card_fin] at hr
    have hs : 0 < 1 - ε^2 := by nlinarith
    have hsqrt := Real.sqrt_pos.mpr hs
    have ht : ε ≤ Real.sqrt (1 - ε^2) :=
      (Real.le_sqrt he.le hs.le).mpr (by nlinarith)
    have hl : Real.log (1 + ε / Real.sqrt (1 - ε^2)) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith [div_le_one_of_le₀ ht hsqrt.le])
    have hc := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1-ε^2) * (N:ℝ))
    have hh : 0 ≤ ε^2 * N * Real.log 2 := by
      have : 0 ≤ Real.log 2 := by linarith
      positivity
    linarith only [hr,hc,hh]
  · rw [max_eq_right he']
    have hr := rank_one_tolerance_lower (by simpa using hN : 2 ≤ Fintype.card (Fin N))
      (cyclicDecoder_latin N) hm hd a b c A G E ha h' he (by linarith)
      (by simpa only [Fintype.card_fin] using hE)
    rw [Fintype.card_fin] at hr
    have hl := Real.log_nonneg ((one_le_inv₀ he).mpr (by linarith))
    have hh : 0 ≤ ε^2 * N * Real.log ε⁻¹ := by positivity
    have ht := mul_le_mul hn h2 (by norm_num) (by positivity)
    linarith only [hr,hh,ht]

end
end TongWorld.ArithmeticCuts
