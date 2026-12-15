import TongWorld.PoissonIntervals
import TongWorld.PoissonCoefficients
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Joint counts in disjoint intervals

Normalize on the full space of labelled tournaments. The joint generating
function determines each limiting atom. The limiting atoms sum to one,
so the convergence also holds in total variation.
-/

namespace TongWorld.TemporalSelection

open Filter Set
open scoped Classical Topology BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Increasing finite boxes suffice to sum the product law, even when some
coordinates have mean zero. -/
theorem poissonProduct_hasSum (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    HasSum (fun m : ι → ℕ => ∏ i, poissonCoefficient (μ i) (m i)) 1 := by
  let q (m : ι → ℕ) := ∏ i, poissonCoefficient (μ i) (m i)
  have hq (m) : 0 ≤ q m := Finset.prod_nonneg fun i _ => poissonCoefficient_nonneg (hμ i) _
  let box (N : ℕ) := Fintype.piFinset (fun _ : ι => Finset.range N)
  have ht : Tendsto (fun N => ∑ m ∈ box N, q m) atTop (𝓝 1) := by
    have h := tendsto_finset_prod Finset.univ (fun i _ =>
      (poissonCoefficient_hasSum (μ i)).tendsto_sum_nat)
    simpa only [q, box, Finset.sum_prod_piFinset, Finset.prod_const_one] using h
  have hb (s : Finset (ι → ℕ)) : ∀ᶠ N in atTop, s ⊆ box N := by
    change ∀ᶠ N in atTop, ∀ m ∈ s, m ∈ box N
    refine (eventually_all_finset s).2 fun m _ => ?_
    simp only [box, Fintype.mem_piFinset, Finset.mem_range]
    exact eventually_all.2 fun i => eventually_gt_atTop (m i)
  change Tendsto (fun s : Finset (ι → ℕ) => ∑ m ∈ s, q m) atTop (𝓝 1)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds hx)).exists
    filter_upwards [eventually_ge_atTop (box N)] with s hs
    exact lt_of_lt_of_le hN (Finset.sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => hq m))
  · intro y hy
    filter_upwards with s
    obtain ⟨N, hs, hN⟩ := ((hb s).and (ht.eventually (gt_mem_nhds hy))).exists
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => hq m)) hN

private theorem tv_of_atom_limits {α : Type*} {p : ℕ → α → ℝ} {q : α → ℝ}
    (hp : ∀ n, HasSum (p n) 1) (hq : HasSum q 1)
    (hp0 : ∀ n m, 0 ≤ p n m) (hq0 : ∀ m, 0 ≤ q m)
    (hlim : ∀ m, Tendsto (fun n => p n m) atTop (𝓝 (q m))) :
    Tendsto (fun n => (∑' m, |p n m - q m|) / 2) atTop (𝓝 0) := by
  let f (n : ℕ) (m : α) := min (p n m) (q m)
  have h0 (n m) : 0 ≤ f n m := le_min (hp0 n m) (hq0 m)
  have hle (n m) : f n m ≤ q m := min_le_right _ _
  have hs (n) : Summable (f n) :=
    Summable.of_nonneg_of_le (h0 n) (hle n) hq.summable
  have hf (m) : Tendsto (fun n => f n m) atTop (𝓝 (q m)) := by
    simpa only [f, min_self] using (hlim m).min (tendsto_const_nhds (x := q m))
  have hoverlap : Tendsto (fun n => ∑' m, f n m) atTop (𝓝 1) := by
    rw [← hq.tsum_eq]
    exact tendsto_tsum_of_dominated_convergence hq.summable hf
      (Eventually.of_forall fun n m => by rw [Real.norm_of_nonneg (h0 n m)]; exact hle n m)
  have hdist (n) : (∑' m, |p n m - q m|) / 2 = 1 - ∑' m, f n m := by
    have ha : HasSum (fun m => |p n m - q m|) (1 + 1 - 2 * ∑' m, f n m) := by
      refine (((hp n).add hq).sub ((hs n).hasSum.mul_left 2)).congr_fun fun m => ?_
      dsimp only [f]
      rcases le_total (p n m) (q m) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    rw [ha.tsum_eq]
    ring
  simp_rw [hdist]
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hoverlap

private theorem noisy_weights (κ a b : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) (hb : ∀ n, b n ∈ Ico 0 (a n)) (t : ℝ) :
    ∃ W : ∀ n, TournamentWorld n → ℝ, (∀ n w, 0 ≤ W n w) ∧
      (∀ n, ∑ w, W n w = 1) ∧
      (∀ H n, noisyObservation κ a b t H n = ∑ w, W n w * H n w) ∧
      (∀ P n, noisyTournamentPosterior κ a b t P n = ∑ w, if P n w then W n w else 0) := by
  let N (n) := groupCriticalEpisodes ((1 - b n / a n) * κ n) t n
  let U (n : ℕ) (w : TournamentWorld n) := positiveTournamentWeight (κ n) (a n) (b n) (N n) w
  let Z (n) := ∑ w, U n w
  have ha (n) := (hb n).1.trans_lt (hb n).2
  have hk (n) : κ n ∈ Icc (0 : ℝ) 1 := ⟨(hκ n).le, hu n⟩
  have hZ (n) : 0 < Z n := positive_tournament_mass_pos (hk n) (ha n) (hb n).1 n (N n)
  refine ⟨fun n w => U n w / Z n, ?_, ?_, ?_, ?_⟩
  · intro n w
    obtain ⟨hl, hr⟩ := tournament_score_mem_Ioc (hk n) w
    exact div_nonneg (pow_nonneg (add_nonneg (mul_nonneg (ha n).le hl.le)
      (mul_nonneg (hb n).1 (sub_nonneg.mpr hr))) _) (hZ n).le
  · intro n
    rw [← Finset.sum_div]
    exact div_self (hZ n).ne'
  · intro H n
    change (∑ w, H n w * U n w) / Z n = _
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by rw [div_mul_eq_mul_div, mul_comm]
  · intro P n
    change (∑ w ∈ Finset.univ.filter (P n), U n w) / Z n = _
    rw [Finset.sum_div, Finset.sum_filter]

/-- Every coordinate of the vector of interval counts has its specified value. -/
def trimerIntervalEvent (l r : ι → ℝ) (m : ι → ℕ) (n : ℕ) (w : TournamentWorld n) : Prop :=
  ∀ j, trimerIntervalCount (l j) (r j) (componentSizes w) = m j

/-- The posterior probability of each count vector converges to the product
of the Poisson masses with intensity times the respective interval lengths. -/
theorem trimer_interval_probability
    (κ a b : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (hb : ∀ n, b n ∈ Ico 0 (a n)) (t : ℝ)
    (l r : ι → ℝ) (hl : ∀ j, 0 ≤ l j) (hr : ∀ j, r j ≤ 1)
    (hlr : ∀ j, l j ≤ r j)
    (hd : Pairwise (fun j k => Disjoint (Ioc (l j) (r j)) (Ioc (l k) (r k))))
    (m : ι → ℕ) :
    Tendsto (noisyTournamentPosterior κ a b t (trimerIntervalEvent l r m)) atTop
      (𝓝 (∏ j, poissonCoefficient (Real.exp (-t) / 3 * (r j - l j)) (m j))) := by
  obtain ⟨W, hW, h1, hobs, hp⟩ := noisy_weights κ a b hκ hu hb t
  let C (n) (w : TournamentWorld n) (j : ι) :=
    trimerIntervalCount (l j) (r j) (componentSizes w)
  let μ (j : ι) := Real.exp (-t) / 3 * (r j - l j)
  have hμ (j) : 0 ≤ μ j := mul_nonneg (by positivity) (sub_nonneg.mpr (hlr j))
  have hgen (z : ι → ℝ) (hz : ∀ j, z j ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => ∑ w, W n w * ∏ j, (z j)^(C n w j)) atTop
        (𝓝 (∏ j, Real.exp (μ j * (z j - 1)))) :=
    (trimer_interval_pgf κ a b hκ hu hb t l r z hl hr hlr hd hz).congr (fun n => hobs _ n)
  refine (joint_poisson_coefficient_limit W C μ hW (fun n => (h1 n).le) hμ hgen m).congr ?_
  intro n
  rw [hp]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact if_congr funext_iff rfl rfl

/-- The joint law on all count vectors converges in total variation. -/
theorem trimer_interval_tv
    (κ a b : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (hb : ∀ n, b n ∈ Ico 0 (a n)) (t : ℝ)
    (l r : ι → ℝ) (hl : ∀ j, 0 ≤ l j) (hr : ∀ j, r j ≤ 1)
    (hlr : ∀ j, l j ≤ r j)
    (hd : Pairwise (fun j k => Disjoint (Ioc (l j) (r j)) (Ioc (l k) (r k)))) :
    Tendsto (fun n => (∑' m : ι → ℕ,
      |noisyTournamentPosterior κ a b t (trimerIntervalEvent l r m) n -
        ∏ j, poissonCoefficient (Real.exp (-t) / 3 * (r j - l j)) (m j)|) / 2)
      atTop (𝓝 0) := by
  obtain ⟨W, hW, h1, _, hp⟩ := noisy_weights κ a b hκ hu hb t
  let μ (j : ι) := Real.exp (-t) / 3 * (r j - l j)
  have hμ (j) : 0 ≤ μ j := mul_nonneg (by positivity) (sub_nonneg.mpr (hlr j))
  refine tv_of_atom_limits ?_ (poissonProduct_hasSum μ hμ) ?_
    (fun m => Finset.prod_nonneg fun j _ => poissonCoefficient_nonneg (hμ j) _)
    (trimer_interval_probability κ a b hκ hu hb t l r hl hr hlr hd)
  · intro n
    let C (w : TournamentWorld n) (j : ι) := trimerIntervalCount (l j) (r j) (componentSizes w)
    have hs := hasSum_sum (s := Finset.univ) (fun w _ => hasSum_ite_eq (C w) (W n w))
    rw [h1] at hs
    refine hs.congr_fun fun m => ?_
    rw [hp]
    simp only [C, trimerIntervalEvent, funext_iff, eq_comm]
  · intro n m
    rw [hp]
    exact Finset.sum_nonneg fun w _ => by split <;> simp [hW]

end
end TongWorld.TemporalSelection
