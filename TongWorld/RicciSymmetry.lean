import TongWorld.MetricFamilies
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Symmetry of the Ricci tensor of the constructed metric connection -/
set_option maxHeartbeats 1000000
namespace TongWorld
open scoped BigOperators Matrix

theorem connectionRicci_antisymmetric {n : ℕ}
    (Γ : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hΓ : ∀ a b c, Differentiable ℝ (Γ a b c))
    (htorsion : ∀ a b c x, Γ a b c x = Γ a c b x)
    (i j : Fin n) (x : Fin n → ℝ) :
    connectionRicci Γ i j x - connectionRicci Γ j i x =
      partialD (tensorConnectionTrace Γ j) i x - partialD (tensorConnectionTrace Γ i) j x := by
  have hpartial (k : Fin n) : partialD (Γ k i j) k x = partialD (Γ k j i) k x := by
    congr 1
    exact funext (fun y => htorsion k i j y)
  have hquad : (∑ k, ∑ l, Γ k j l x * Γ l i k x) =
      ∑ k, ∑ l, Γ k i l x * Γ l j k x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  unfold connectionRicci tensorConnectionTrace
  rw [partialD_sum _ (fun k => hΓ k j k), partialD_sum _ (fun k => hΓ k i k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [hpartial, htorsion _ i j x]
  rw [hquad]
  ring

theorem metric_volume_contDiff_order {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (g : (Fin n → ℝ) → Matrix I I ℝ) (sign : ℝ) (r : WithTop ℕ∞)
    (hg : ∀ i j, ContDiff ℝ r (fun y => g y i j)) (hpos : ∀ x, 0 < sign * (g x).det) :
    ContDiff ℝ r (metricVolume g sign) :=
  (contDiff_const.mul (matrix_det_field_contDiff r g hg)).sqrt (fun x => (hpos x).ne')

theorem metric_logvolume_partialD {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign : ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j))
    (hpos : ∀ x, 0 < sign * (g x).det) (hsym : ∀ x i j, g x i j = g x j i)
    (k : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => Real.log (metricVolume g sign y)) k x =
      tensorConnectionTrace (leviCivitaConnection g) k x := by
  have hv := metric_volume_contDiff g sign hg hpos
  have hne : metricVolume g sign x ≠ 0 := (Real.sqrt_pos.mpr (hpos x)).ne'
  have hd := ((hv.differentiable (by norm_num) x).hasFDerivAt.log hne).fderiv
  unfold partialD
  rw [hd]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  change (metricVolume g sign x)⁻¹ * partialD (metricVolume g sign) k x = _
  rw [metric_volume_connection_trace g sign hg hpos hsym, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rfl

/-- Ricci symmetry follows from the torsion-free quadratic cancellation and
the equality of mixed derivatives of the actual log volume. -/
theorem metricRicci_symmetric {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign : ℝ)
    (hg : ∀ i j, ContDiff ℝ 2 (fun y => g y i j))
    (hpos : ∀ x, 0 < sign * (g x).det) (hsym : ∀ x i j, g x i j = g x j i)
    (i j : Fin n) (x : Fin n → ℝ) :
    connectionRicci (leviCivitaConnection g) i j x =
      connectionRicci (leviCivitaConnection g) j i x := by
  have hdet (y : Fin n → ℝ) : (g y).det ≠ 0 := by
    intro hz
    have hp := hpos y
    rw [hz,mul_zero] at hp
    exact lt_irrefl 0 hp
  have hΓ (a b c : Fin n) : ContDiff ℝ 1 (leviCivitaConnection g a b c) := by
    have hh := joint_leviCivita_contDiff (r := 1) (fun _ : ℝ => g)
      (fun i j => (hg i j).comp contDiff_snd) (fun _ => hdet) a b c
    have hs : ContDiff ℝ 1 (fun x : Fin n → ℝ => ((0 : ℝ), x)) :=
      contDiff_const.prodMk contDiff_id
    simpa only [Function.comp_def] using hh.comp hs
  have he := connectionRicci_antisymmetric (leviCivitaConnection g)
    (fun a b c => (hΓ a b c).differentiable (by norm_num))
    (leviCivita_torsion_free g hsym) i j x
  have htrace (k : Fin n) : tensorConnectionTrace (leviCivitaConnection g) k =
      partialD (fun y => Real.log (metricVolume g sign y)) k := by
    funext y
    exact (metric_logvolume_partialD g sign (fun a b => (hg a b).of_le (by norm_num))
      hpos hsym k y).symm
  rw [htrace j,htrace i] at he
  have hlog : ContDiff ℝ 2 (fun y => Real.log (metricVolume g sign y)) :=
    (metric_volume_contDiff_order g sign 2 hg hpos).log
      (fun y => (Real.sqrt_pos.mpr (hpos y)).ne')
  rw [partialD_commute _ hlog j i x, sub_self] at he
  exact sub_eq_zero.mp he

end TongWorld
