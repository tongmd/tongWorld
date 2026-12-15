import TongWorld.TournamentTV

/-! # Moving offsets and drift of the critical tournament window

A converging sequence of offsets has the same limits as its fixed endpoint.
We compare unnormalized weights before forming ratios. An exact identity for
the episode count then transfers these conclusions to a misspecified scale.
-/

namespace TongWorld.TemporalSelection

open Filter Set
open scoped Classical Topology BigOperators
noncomputable section

private theorem tendsto_moving_antitone {A : ℝ → ℕ → ℝ} {L : ℝ → ℝ}
    (ha : ∀ n, Antitone (fun s => A s n))
    (hc : Continuous L) (hf : ∀ s, Tendsto (A s) atTop (nhds (L s)))
    {u : ℕ → ℝ} {t : ℝ} (hlim : Tendsto u atTop (nhds t)) :
    Tendsto (fun n => A (u n) n) atTop (nhds (L t)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have hclose : ∀ᶠ s in 𝓝[>] t, y < L s :=
      ((hc.tendsto t).eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hts⟩ := (hclose.and self_mem_nhdsWithin).exists
    filter_upwards [(hf s).eventually (lt_mem_nhds hs),
      hlim.eventually (gt_mem_nhds (show t < s from hts))] with n hn hu
    exact lt_of_lt_of_le hn (ha n hu.le)
  · intro y hy
    have hclose : ∀ᶠ s in 𝓝[<] t, L s < y :=
      ((hc.tendsto t).eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hst⟩ := (hclose.and self_mem_nhdsWithin).exists
    filter_upwards [(hf s).eventually (gt_mem_nhds hs),
      hlim.eventually (lt_mem_nhds (show s < t from hst))] with n hn hu
    exact lt_of_le_of_lt (ha n hu.le) hn

private theorem critical_weight_antitone {n : ℕ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (w : TournamentWorld n) :
    Antitone (fun s => tournamentWeight n (groupCriticalEpisodes r s n) r n w) := by
  intro s t hst
  obtain ⟨hp, hu⟩ := tournament_score_mem_Ioc hr w
  apply pow_le_pow_of_le_one hp.le hu
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (add_le_add_left hst _)
    (div_nonneg (by positivity) hr.1))

/-- The actual full partition along any sequence of offsets converging to t. -/
theorem moving_criticalPartition_limit (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) {u : ℕ → ℝ} {t : ℝ} (hlim : Tendsto u atTop (nhds t)) :
    Tendsto (fun n => criticalPartition κ (u n) n) atTop (nhds (Real.exp (Real.exp (-t) / 3))) := by
  refine tendsto_moving_antitone (A := criticalPartition κ)
    (L := fun s => Real.exp (Real.exp (-s) / 3)) ?_ (by fun_prop)
    (criticalPartition_limit κ hκ hu) hlim
  intro n s r hsr
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ =>
    critical_weight_antitone ⟨(hκ n).le, hu n⟩ w hsr) (by positivity)

/-- Every continuously limiting event partition inherits convergence along a
moving offset. The event can depend on size, and must be fixed across offsets. -/
theorem moving_eventPartition_limit (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) (P : ∀ n, TournamentWorld n → Prop)
    {L : ℝ → ℝ} (hc : Continuous L)
    (hf : ∀ s, Tendsto (eventPartition κ s P) atTop (nhds (L s)))
    {u : ℕ → ℝ} {t : ℝ} (hlim : Tendsto u atTop (nhds t)) :
    Tendsto (fun n => eventPartition κ (u n) P n) atTop (nhds (L t)) := by
  refine tendsto_moving_antitone (A := fun s => eventPartition κ s P) ?_ hc hf hlim
  intro n s r hsr
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ =>
    critical_weight_antitone ⟨(hκ n).le, hu n⟩ w hsr) (by positivity)

theorem moving_modularClass_limit (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) {u : ℕ → ℝ} {t : ℝ} (hlim : Tendsto u atTop (nhds t)) (m : ℕ) :
    Tendsto (fun n => eventPartition κ (u n) (modularClass m) n) atTop
      (nhds ((Real.exp (-t) / 3)^m / (m.factorial : ℝ))) :=
  moving_eventPartition_limit κ hκ hu (modularClass m)
    (L := fun s => (Real.exp (-s) / 3)^m / (m.factorial : ℝ))
    (by fun_prop) (fun s => modularClass_limit κ hκ hu s m) hlim

theorem moving_modularEvent_limit (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) {u : ℕ → ℝ} {t : ℝ} (hlim : Tendsto u atTop (nhds t)) :
    Tendsto (fun n => eventPartition κ (u n) modularEvent n) atTop
      (nhds (Real.exp (Real.exp (-t) / 3))) :=
  moving_eventPartition_limit κ hκ hu modularEvent
    (L := fun s => Real.exp (Real.exp (-s) / 3))
    (by fun_prop) (modularEvent_limit κ hκ hu) hlim

theorem moving_acyclicEvent_limit (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) {u : ℕ → ℝ} {t : ℝ} (hlim : Tendsto u atTop (nhds t)) :
    Tendsto (fun n => eventPartition κ (u n) acyclicEvent n) atTop (nhds 1) := by
  rw [acyclicEvent_eq]
  simpa using moving_modularClass_limit κ hκ hu hlim 0

theorem moving_tournament_posterior_limits (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) {u : ℕ → ℝ} {t : ℝ} (hlim : Tendsto u atTop (nhds t)) :
    Tendsto (fun n => eventPosterior κ (u n) modularEvent n) atTop (nhds 1) ∧
    (∀ m : ℕ, Tendsto (fun n => eventPosterior κ (u n) (modularClass m) n) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)) * (Real.exp (-t) / 3)^m / (m.factorial : ℝ)))) ∧
    Tendsto (fun n => eventPosterior κ (u n) acyclicEvent n) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)))) := by
  have ht := moving_criticalPartition_limit κ hκ hu hlim
  have hp := (Real.exp_pos (Real.exp (-t) / 3)).ne'
  refine ⟨?_, fun m => ?_, ?_⟩
  · simpa only [eventPosterior, div_self hp] using
      (moving_modularEvent_limit κ hκ hu hlim).div ht hp
  · convert (moving_modularClass_limit κ hκ hu hlim m).div ht hp using 2
    rw [Real.exp_neg (Real.exp (-t) / 3)]
    ring
  · simpa only [eventPosterior, Real.exp_neg (Real.exp (-t) / 3), one_div] using
      (moving_acyclicEvent_limit κ hκ hu hlim).div ht hp

theorem moving_tournament_count_tv (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) {u : ℕ → ℝ} {t : ℝ} (hlim : Tendsto u atTop (nhds t))
    (C : ∀ n, TournamentWorld n → ℕ) (hC : CountsModularTrimers C) :
    Tendsto (fun n => countTotalVariation
      (fun m => eventPosterior κ (u n) (tournamentCountEvent C m) n)
      (trimerPoissonMass t)) atTop (nhds 0) := by
  let W (n) := tournamentWeight n (groupCriticalEpisodes (κ n) (u n) n) (κ n) n
  have hw (n w) : 0 < W n w :=
    pow_pos (tournament_score_mem_Ioc ⟨(hκ n).le, hu n⟩ w).1 _
  have hpos (n) : 0 < ∑ w, W n w :=
    Finset.sum_pos (fun w _ => hw n w) Finset.univ_nonempty
  have he (P : ∀ n, TournamentWorld n → Prop) (n) :
      eventPosterior κ (u n) P n = (∑ w ∈ Finset.univ.filter (P n), W n w) / ∑ w, W n w :=
    div_div_div_cancel_right₀ (by positivity : (n.factorial : ℝ) ≠ 0) _ _
  simp_rw [he]
  exact tournament_count_tv_of_class_limits W (fun n w => (hw n w).le) hpos t
    (fun m => ((moving_tournament_posterior_limits κ hκ hu hlim).2.1 m).congr
      (he (modularClass m))) C hC

theorem moving_tournament_trimer_count_tv (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) {u : ℕ → ℝ} {t : ℝ} (hlim : Tendsto u atTop (nhds t)) :
    Tendsto (fun n => countTotalVariation
      (fun m => eventPosterior κ (u n) (tournamentCountEvent tournamentTrimerCount m) n)
      (trimerPoissonMass t)) atTop (nhds 0) :=
  moving_tournament_count_tv κ hκ hu hlim _ trimer_count_on_modular

/-- Re-express the count computed with scale K as an offset in the true scale κ. -/
def effectiveCriticalOffset (κ K : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  κ n / K n * (Real.log n + t) - Real.log n

/-- The offset change takes place before flooring, hence preserves the exact
integer episode count, including clipping at zero. -/
theorem criticalEpisodes_rescale (κ K : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (t : ℝ) (n : ℕ) :
    groupCriticalEpisodes (κ n) (effectiveCriticalOffset κ K t n) n =
      groupCriticalEpisodes (K n) t n := by
  unfold groupCriticalEpisodes effectiveCriticalOffset
  rw [add_sub_cancel]
  congr 1
  have hp := hκ n
  by_cases hz : K n = 0
  · simp [hz]
  field_simp
  ring

/-- Second-order mismatch of the true penalty and a first-order approximation
produces a finite shift when ε log n has a finite limit. -/
theorem critical_offset_drift {κ ε c : ℕ → ℝ} {H M₂ ℓ : ℝ}
    (hrel : ∀ᶠ n in atTop, κ n / (H * ε n) = 1 - c n * ε n)
    (hc : Tendsto c atTop (nhds (M₂ / (2 * H)))) (he : Tendsto ε atTop (nhds 0))
    (helog : Tendsto (fun n => ε n * Real.log n) atTop (nhds ℓ)) (t : ℝ) :
    Tendsto (effectiveCriticalOffset κ (fun n => H * ε n) t) atTop
      (nhds (t - ℓ * M₂ / (2 * H))) := by
  have h := (tendsto_const_nhds (x := t)).sub (hc.mul (helog.add (he.mul_const t)))
  rw [show t - M₂ / (2 * H) * (ℓ + 0 * t) = t - ℓ * M₂ / (2 * H) by ring] at h
  apply h.congr'
  filter_upwards [hrel] with n hn
  dsimp [effectiveCriticalOffset]
  rw [hn]
  ring

/-- Use scale K in the episode count and the true penalty κ in each likelihood. -/
def prescribedScalePosterior (κ K : ℕ → ℝ) (t : ℝ) (P : ∀ n, TournamentWorld n → Prop)
    (n : ℕ) : ℝ :=
  (∑ w ∈ Finset.univ.filter (P n), tournamentWeight n (groupCriticalEpisodes (K n) t n)
    (κ n) n w) / ∑ w, tournamentWeight n (groupCriticalEpisodes (K n) t n) (κ n) n w

theorem prescribedScalePosterior_eq (κ K : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (t : ℝ) (P : ∀ n, TournamentWorld n → Prop) (n : ℕ) :
    prescribedScalePosterior κ K t P n =
      eventPosterior κ (effectiveCriticalOffset κ K t n) P n := by
  simp only [prescribedScalePosterior, eventPosterior, eventPartition, criticalPartition,
    tournamentPartition, criticalEpisodes_rescale κ K hκ]
  exact (div_div_div_cancel_right₀ (by positivity : (n.factorial : ℝ) ≠ 0) _ _).symm

/-- The shifted Poisson law concerns the actual three-vertex component count,
with episode counts computed from H ε and weights computed from κ. -/
theorem shifted_tournament_trimer_count_tv {κ ε c : ℕ → ℝ} {H M₂ ℓ : ℝ}
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (hrel : ∀ᶠ n in atTop, κ n / (H * ε n) = 1 - c n * ε n)
    (hc : Tendsto c atTop (nhds (M₂ / (2 * H)))) (he : Tendsto ε atTop (nhds 0))
    (helog : Tendsto (fun n => ε n * Real.log n) atTop (nhds ℓ)) (t : ℝ) :
    Tendsto (fun n => countTotalVariation
      (fun m => prescribedScalePosterior κ (fun j => H * ε j) t
        (tournamentCountEvent tournamentTrimerCount m) n)
      (trimerPoissonMass (t - ℓ * M₂ / (2 * H)))) atTop (nhds 0) := by
  simp_rw [prescribedScalePosterior_eq κ _ hκ]
  exact moving_tournament_trimer_count_tv κ hκ hu (critical_offset_drift hrel hc he helog t)

end

end TongWorld.TemporalSelection
