import TongWorld.ObserverMeasureAndGroupUniversality

/-! # Fallible records at a critical episode count

A deterministic comparison transfers clean, unnormalized partition limits to
fallible records. Its error is uniform over all worlds and all positive record
contrasts, including a contrast tending to zero. The comparison takes place
before normalization, so it also applies to a chosen class of worlds.
-/

namespace TongWorld.TemporalSelection

open Filter Set
open scoped Topology BigOperators
noncomputable section

/-- When ρ M exceeds σ N by D, the power at ρ is bounded by the power at σ
plus a uniform exponentially small error. Here x is the one-episode failure rate. -/
theorem fallible_power_comparison {M N : ℕ} {ρ σ x D : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hgap : σ * (N : ℝ) + D ≤ ρ * (M : ℝ)) :
    (1 - ρ * x)^M ≤ (1 - σ * x)^N + Real.exp (-D) := by
  have hr : ρ * x ≤ 1 := (mul_le_of_le_one_left hx.1 hρ.2).trans hx.2
  have hs : σ * x ≤ x := mul_le_of_le_one_left hx.1 hσ.2
  have he : (1 - ρ * x)^M ≤ Real.exp (-(ρ * (M : ℝ) * x)) := by
    have hu : 1 - ρ * x ≤ Real.exp (-(ρ * x)) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hr) hu M).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine he.trans ?_
  by_cases hbad : D ≤ ρ * (M : ℝ) * x
  · exact le_trans (Real.exp_le_exp.mpr (neg_le_neg hbad))
      (le_add_of_nonneg_left (pow_nonneg (sub_nonneg.mpr (hs.trans hx.2)) _))
  have hsmall := lt_of_not_ge hbad
  have hL := mul_nonneg hρ.1 (Nat.cast_nonneg (α := ℝ) M)
  have hstrict : σ * (N : ℝ) < ρ * (M : ℝ) * (1 - σ * x) := by
    linarith only [hgap, hsmall, mul_le_mul_of_nonneg_left hs hL]
  have hpos : 0 < 1 - σ * x := by
    by_contra! h
    exact (not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos hL h).trans
      (mul_nonneg hσ.1 (Nat.cast_nonneg N)))) hstrict
  have hl : -(σ * x) / (1 - σ * x) ≤ Real.log (1 - σ * x) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    rw [show -(σ * x) / (1 - σ * x) = 1 - (1 - σ * x)⁻¹ by field_simp]
    linarith
  refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
  rw [← Real.exp_log (pow_pos hpos N), Real.log_pow, Real.exp_le_exp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N))
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_right hstrict.le hx.1]

-- The extra n in the gap leaves exp(-n) after summing weights bounded by exp(n²).
private theorem critical_episode_gap {κ ρ σ : ℕ → ℝ}
    (hκ : ∀ n, κ n ∈ Ioc (0 : ℝ) 1)
    (hρ : ∀ n, ρ n ∈ Ioc (0 : ℝ) 1) (hσ : ∀ n, σ n ∈ Ioc (0 : ℝ) 1)
    {s t : ℝ} (hst : s < t) :
    ∀ᶠ n : ℕ in atTop,
      σ n * (groupCriticalEpisodes (σ n * κ n) s n : ℝ) + ((n : ℝ)^2 + n) ≤
        ρ n * (groupCriticalEpisodes (ρ n * κ n) t n : ℝ) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := tendsto_atTop_add_const_right _ s (Real.tendsto_log_atTop.comp hcast)
  filter_upwards [hlog.eventually_ge_atTop 0, hcast.eventually_ge_atTop 1,
    hcast.eventually_ge_atTop (3 / (t - s))] with n hA hn hsep
  change 0 ≤ Real.log (n : ℝ) + s at hA
  have hk := (hκ n).1
  have hr := (hρ n).1
  have hs := (hσ n).1
  let q := (n : ℝ)^3 / κ n
  have heq (r u : ℝ) (hr' : 0 < r) :
      r * ((n : ℝ)^3 / (r * κ n) * (Real.log n + u)) = q * (Real.log n + u) := by
    dsimp [q]
    field_simp
    ring
  have hlow : q * (Real.log n + t) <
      ρ n * (groupCriticalEpisodes (ρ n * κ n) t n : ℝ) + ρ n := by
    rw [← heq _ t hr, ← mul_add_one]
    exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) hr
  have hhigh : σ n * (groupCriticalEpisodes (σ n * κ n) s n : ℝ) ≤
      q * (Real.log n + s) := by
    rw [← heq _ s hs]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (by positivity) hA)) hs.le
  have hd := sub_pos.mpr hst
  have hδ : 3 ≤ (n : ℝ) * (t - s) := (div_le_iff₀ hd).mp hsep
  have hq : (n : ℝ)^3 ≤ q :=
    le_div_self (by positivity) hk (hκ n).2
  have hgap : (n : ℝ)^2 + n + 1 ≤ q * (t - s) := by
    calc
      _ ≤ 3 * (n : ℝ)^2 := by nlinarith
      _ ≤ (n : ℝ)^3 * (t - s) := by
        linarith only [mul_le_mul_of_nonneg_right hδ (sq_nonneg (n : ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_right hq hd.le
  linarith only [hgap, hhigh, hlow, (hρ n).2]

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

/-- Weighted likelihood with contrast ρ, after removing the common successful
record factor. The clean case has contrast one. -/
def recordPartition (W F : ∀ n, ι n → ℝ) (κ ρ : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ i, W n i * (1 - ρ n + ρ n * F n i) ^ groupCriticalEpisodes (ρ n * κ n) t n

private theorem recordPartition_compare {W F : ∀ n, ι n → ℝ}
    (hw : ∀ n i, 0 ≤ W n i) (hmass : ∀ n, ∑ i, W n i ≤ Real.exp ((n : ℝ)^2))
    (hf : ∀ n i, F n i ∈ Icc (0 : ℝ) 1)
    {κ ρ σ : ℕ → ℝ} (hκ : ∀ n, κ n ∈ Ioc (0 : ℝ) 1)
    (hρ : ∀ n, ρ n ∈ Ioc (0 : ℝ) 1) (hσ : ∀ n, σ n ∈ Ioc (0 : ℝ) 1)
    {s t : ℝ} (hst : s < t) :
    ∀ᶠ n : ℕ in atTop, recordPartition W F κ ρ t n ≤
      recordPartition W F κ σ s n + Real.exp (-(n : ℝ)) := by
  filter_upwards [critical_episode_gap hκ hρ hσ hst] with n hgap
  have hpoint (i : ι n) := fallible_power_comparison
    (show ρ n ∈ Icc (0 : ℝ) 1 from ⟨(hρ n).1.le, (hρ n).2⟩)
    (show σ n ∈ Icc (0 : ℝ) 1 from ⟨(hσ n).1.le, (hσ n).2⟩)
    (show 1 - F n i ∈ Icc (0 : ℝ) 1 from
      ⟨sub_nonneg.mpr (hf n i).2, sub_le_self _ (hf n i).1⟩) hgap
  have heq (r y : ℝ) : 1 - r * (1 - y) = 1 - r + r * y := by ring
  simp_rw [heq] at hpoint
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw n i))
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  refine hsum.trans (add_le_add_left ?_ _)
  refine (mul_le_mul_of_nonneg_right (hmass n) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- An arbitrary positive contrast and an arbitrary positive penalty, both at
most one, preserve the continuous clean limit under the rescaled episode count. -/
theorem fallible_record_partition_limit_varying {W F : ∀ n, ι n → ℝ}
    (hw : ∀ n i, 0 ≤ W n i) (hmass : ∀ n, ∑ i, W n i ≤ Real.exp ((n : ℝ)^2))
    (hf : ∀ n i, F n i ∈ Icc (0 : ℝ) 1)
    {κ ρ : ℕ → ℝ} (hκ : ∀ n, κ n ∈ Ioc (0 : ℝ) 1)
    (hρ : ∀ n, ρ n ∈ Ioc (0 : ℝ) 1)
    {Z : ℝ → ℝ} (hZ : Continuous Z)
    (hclean : ∀ t : ℝ, Tendsto (fun n => ∑ i, W n i * F n i ^ groupCriticalEpisodes (κ n) t n)
      atTop (nhds (Z t))) (t : ℝ) :
    Tendsto (recordPartition W F κ ρ t) atTop (nhds (Z t)) := by
  have hone : ∀ _n : ℕ, (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := fun _ => ⟨zero_lt_one, le_rfl⟩
  have hclean' (s : ℝ) : Tendsto (recordPartition W F κ (fun _ => 1) s) atTop (nhds (Z s)) := by
    unfold recordPartition
    simpa using hclean s
  have herr : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have hclose : ∀ᶠ s in 𝓝[>] t, y < Z s :=
      ((hZ.tendsto t).eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hts⟩ := (hclose.and self_mem_nhdsWithin).exists
    have hcomp := recordPartition_compare hw hmass hf hκ hone hρ (show t < s from hts)
    have hl := ((hclean' s).sub herr).eventually (lt_mem_nhds (by simpa using hs : y < Z s - 0))
    filter_upwards [hcomp, hl] with n hc hn
    exact lt_of_lt_of_le hn (sub_le_iff_le_add.mpr hc)
  · intro y hy
    have hclose : ∀ᶠ s in 𝓝[<] t, Z s < y :=
      ((hZ.tendsto t).eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hst⟩ := (hclose.and self_mem_nhdsWithin).exists
    have hcomp := recordPartition_compare hw hmass hf hκ hρ hone (show s < t from hst)
    have hl := ((hclean' s).add herr).eventually (gt_mem_nhds (by simpa using hs : Z s + 0 < y))
    filter_upwards [hcomp, hl] with n hc hn
    exact lt_of_le_of_lt hc hn

/-- Fixed-penalty form with the clean and fallible partition sums displayed. -/
theorem fallible_record_partition_limit {W F : ∀ n, ι n → ℝ}
    (hw : ∀ n i, 0 ≤ W n i) (hmass : ∀ n, ∑ i, W n i ≤ Real.exp ((n : ℝ)^2))
    (hf : ∀ n i, F n i ∈ Icc (0 : ℝ) 1)
    {κ : ℝ} (hκ : 0 < κ) (hu : κ ≤ 1)
    {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ∈ Ioc (0 : ℝ) 1)
    {Z : ℝ → ℝ} (hZ : Continuous Z)
    (hclean : ∀ t : ℝ, Tendsto (fun n => ∑ i, W n i * F n i ^ groupCriticalEpisodes κ t n)
      atTop (nhds (Z t))) (t : ℝ) :
    Tendsto (fun n => ∑ i, W n i * (1 - ρ n + ρ n * F n i) ^
      groupCriticalEpisodes (ρ n * κ) t n) atTop (nhds (Z t)) :=
  fallible_record_partition_limit_varying (κ := fun _ => κ) hw hmass hf
    (fun _ => ⟨hκ, hu⟩) hρ hZ hclean t

/-- Removing the successful record probability from both unnormalized sums
leaves the contrast 1-b/a. This cancellation is exact before taking limits. -/
theorem positive_record_ratio {I : Type*} [Fintype I] (V W F : I → ℝ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (N : ℕ) :
    (∑ i, V i * (a * F i + b * (1 - F i)) ^ N) /
      (∑ i, W i * (a * F i + b * (1 - F i)) ^ N) =
    (∑ i, V i * (1 - (1 - b / a) + (1 - b / a) * F i) ^ N) /
      (∑ i, W i * (1 - (1 - b / a) + (1 - b / a) * F i) ^ N) := by
  have hfactor (U : I → ℝ) :
      (∑ i, U i * (a * F i + b * (1 - F i)) ^ N) =
      a ^ N * (∑ i, U i * (1 - (1 - b / a) + (1 - b / a) * F i) ^ N) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : a * F i + b * (1 - F i) = a * (1 - (1 - b / a) + (1 - b / a) * F i) := by
      field_simp
      ring
    rw [he, mul_pow]
    ring
  rw [hfactor V, hfactor W, mul_div_mul_left _ _ (pow_ne_zero N ha.ne')]

/-- Equal positive recording probabilities on success and failure preserve
every prior class ratio, at any number of episodes. -/
theorem uninformative_record_ratio {I : Type*} [Fintype I] (V W F : I → ℝ)
    {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (∑ i, V i * (a * F i + a * (1 - F i)) ^ N) /
      (∑ i, W i * (a * F i + a * (1 - F i)) ^ N) = (∑ i, V i) / ∑ i, W i := by
  rw [positive_record_ratio V W F ha a N]
  simp [ha.ne']

/-- Ratios of class and total likelihoods for an actual positive-record model.
The class weight V can be the indicator of any event times the prior W. -/
theorem fallible_record_posterior_limit {V W F : ∀ n, ι n → ℝ}
    (hv : ∀ n i, V n i ∈ Icc 0 (W n i))
    (hmass : ∀ n, ∑ i, W n i ≤ Real.exp ((n : ℝ)^2))
    (hf : ∀ n i, F n i ∈ Icc (0 : ℝ) 1)
    {κ a b : ℕ → ℝ} (hκ : ∀ n, κ n ∈ Ioc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Ico 0 (a n))
    {Y Z : ℝ → ℝ} (hY : Continuous Y) (hZ : Continuous Z)
    (hclass : ∀ t : ℝ, Tendsto (fun n => ∑ i, V n i * F n i ^ groupCriticalEpisodes (κ n) t n)
      atTop (nhds (Y t)))
    (htotal : ∀ t : ℝ, Tendsto (fun n => ∑ i, W n i * F n i ^ groupCriticalEpisodes (κ n) t n)
      atTop (nhds (Z t))) (t : ℝ) (hpos : 0 < Z t) :
    Tendsto (fun n =>
      (∑ i, V n i * (a n * F n i + b n * (1 - F n i)) ^
        groupCriticalEpisodes ((1 - b n / a n) * κ n) t n) /
      (∑ i, W n i * (a n * F n i + b n * (1 - F n i)) ^
        groupCriticalEpisodes ((1 - b n / a n) * κ n) t n)) atTop (nhds (Y t / Z t)) := by
  have ha (n) : 0 < a n := (hb n).1.trans_lt (hb n).2
  have hρ (n) : 1 - b n / a n ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (ha n)).mpr (hb n).2),
      sub_le_self _ (div_nonneg (hb n).1 (ha n).le)⟩
  have hv0 (n i) := (hv n i).1
  have hwm (n i) := (hv n i).1.trans (hv n i).2
  have hvm (n) : ∑ i, V n i ≤ Real.exp ((n : ℝ)^2) :=
    (Finset.sum_le_sum fun i _ => (hv n i).2).trans (hmass n)
  have hc := fallible_record_partition_limit_varying hv0 hvm hf hκ hρ hY hclass t
  have ht := fallible_record_partition_limit_varying hwm hmass hf hκ hρ hZ htotal t
  exact (hc.div ht hpos.ne').congr fun n =>
    (positive_record_ratio (V n) (W n) (F n) (ha n) (b n) _).symm

end

end TongWorld.TemporalSelection
