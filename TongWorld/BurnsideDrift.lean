import TongWorld.MovingWindow

/-! # Second-order displacement from first-order clock calibration -/

namespace TongWorld.TemporalSelection
open Filter
open scoped Classical
noncomputable section

private theorem exp_defect_limit {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (nhds 0)) (u : ℝ) :
    Tendsto (fun n => (Real.exp (-(ε n) * u) - 1 + ε n * u) / ε n ^ 2)
      atTop (nhds (u ^ 2 / 2)) := by
  have ht : Tendsto (fun n => |-(ε n) * u|) atTop (nhds 0) := by
    simpa using (hε.neg.mul_const u).abs
  have hz : Tendsto (fun n => ε n * |u|^3 * (4 / (6 * 3))) atTop (nhds 0) := by
    simpa using (hε.mul_const (|u|^3)).mul_const (4 / (6 * 3))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have he := hp n
  have hb := Real.exp_bound (x := -(ε n) * u) hn.le (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_mul, abs_of_pos he] at hb
  rw [Real.norm_eq_abs]
  rw [show (Real.exp (-(ε n) * u) - 1 + ε n * u) / ε n ^ 2 - u ^ 2 / 2 =
    (Real.exp (-(ε n) * u) - (1 + -(ε n) * u + (-(ε n) * u)^2 / 2)) / ε n ^ 2
      by field_simp; ring, abs_div, abs_of_pos (sq_pos_of_pos he)]
  rw [div_le_iff₀ (sq_pos_of_pos he)]
  convert hb using 1 <;> ring_nf

variable (Γ Ω : Type*) [Group Γ] [Fintype Γ] [Fintype Ω] [DecidableEq Ω] [MulAction Γ Ω]

def burnsideSecondMoment : ℝ :=
  (1 / (Fintype.card Γ : ℝ)) *
    ∑ g : Γ, (fixCount Ω g : ℝ) * (Real.log (fixCount Ω g))^2

private theorem cycle_factor_exp (α : ℝ) :
    cycleMeasureFactor Γ Ω (1 - α) =
      (1 / (Fintype.card Γ : ℝ)) * ∑ g : Γ,
        (fixCount Ω g : ℝ) * Real.exp (-α * Real.log (fixCount Ω g)) := by
  unfold cycleMeasureFactor
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : fixCount Ω g = 0
  · simp [hg]
  have hp : 0 < (fixCount Ω g : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg
  rw [if_neg hg, Real.rpow_def_of_pos hp, show Real.log (fixCount Ω g) * (1 - α) =
    Real.log (fixCount Ω g) + -α * Real.log (fixCount Ω g) by ring, Real.exp_add, Real.exp_log hp]

theorem burnside_second_order [MulAction.IsPretransitive Γ Ω] (hΩ : 2 ≤ Fintype.card Ω)
    {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n => (burnsideEntropyAmplitude Γ Ω * ε n - kappaEff Γ Ω (1 - ε n)) /
      ε n ^ 2) atTop (nhds (burnsideSecondMoment Γ Ω / 2)) := by
  letI : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  let F (g : Γ) : ℝ := fixCount Ω g
  have h := (tendsto_finset_sum (Finset.univ : Finset Γ) fun g _ =>
    (exp_defect_limit hp hε (Real.log (F g))).const_mul (F g)).const_mul
      (1 / (Fintype.card Γ : ℝ))
  have hsum : (1 / (Fintype.card Γ : ℝ)) * ∑ g, F g = 1 := by
    have h₁ := cycleMeasureFactor_one Γ Ω
    simpa [cycle_factor_exp Γ Ω 0, F] using
      (cycle_factor_exp Γ Ω 0).symm.trans (by simpa using h₁)
  have hlim : (1 / (Fintype.card Γ : ℝ)) * (∑ g, F g * (Real.log (F g)^2 / 2)) =
      burnsideSecondMoment Γ Ω / 2 := by
    simp only [burnsideSecondMoment, F, ← mul_div_assoc, ← Finset.sum_div]
  rw [hlim] at h
  refine h.congr fun n => ?_
  rw [kappaEff, cycle_factor_exp]
  conv_rhs => enter [1, 2, 1]; rw [← hsum]
  have hcond (g : Γ) : (if fixCount Ω g = 0 then (0 : ℝ) else
      (fixCount Ω g : ℝ) * Real.log (fixCount Ω g)) =
      (fixCount Ω g : ℝ) * Real.log (fixCount Ω g) := by
    by_cases h : fixCount Ω g = 0 <;> simp [h]
  simp only [burnsideEntropyAmplitude, hcond, F, ← mul_div_assoc, ← Finset.sum_div,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one]
  simp_rw [mul_left_comm (fixCount Ω _ : ℝ) (ε n), ← Finset.mul_sum]
  ring

/-- The shift is obtained from the finite action alone. The coefficient
of the quadratic term is not an additional hypothesis. -/
theorem action_shifted_trimer_tv [MulAction.IsPretransitive Γ Ω] (hΩ : 2 ≤ Fintype.card Ω)
    {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (nhds 0))
    {ℓ : ℝ} (hl : Tendsto (fun n => ε n * Real.log n) atTop (nhds ℓ)) (t : ℝ) :
    Tendsto (fun n => countTotalVariation
      (fun m => prescribedScalePosterior (fun j => kappaEff Γ Ω (1 - ε j))
        (fun j => burnsideEntropyAmplitude Γ Ω * ε j) t
        (tournamentCountEvent tournamentTrimerCount m) n)
      (trimerPoissonMass (t - ℓ * burnsideSecondMoment Γ Ω / (2 * burnsideEntropyAmplitude Γ Ω))))
      atTop (nhds 0) := by
  let H := burnsideEntropyAmplitude Γ Ω
  have hH : 0 < H := burnsideEntropyAmplitude_pos Γ Ω hΩ
  have hk n := kappaEff_pos_lt_one_of_lt_one Γ Ω hΩ (sub_lt_self 1 (hp n))
  have hc := (burnside_second_order Γ Ω hΩ hp hε).div_const H
  rw [show burnsideSecondMoment Γ Ω / 2 / H = burnsideSecondMoment Γ Ω / (2 * H) by ring] at hc
  refine shifted_tournament_trimer_count_tv (fun n => (hk n).1) (fun n => (hk n).2.le)
    ?_ hc hε hl t
  apply Eventually.of_forall
  intro n
  have hn := hp n
  change kappaEff Γ Ω (1 - ε n) / (H * ε n) = 1 -
    ((H * ε n - kappaEff Γ Ω (1 - ε n)) / ε n ^ 2 / H) * ε n
  field_simp
  ring

end
end TongWorld.TemporalSelection
