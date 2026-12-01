import TongWorld.Variational
import TongWorld.Selection

/-! # Finite exponential families and fluctuation response
A fixed positive reference measure and fixed energies determine a one-parameter
family. The parameter β is a resource penalty; physical inverse temperature is
an additional interpretation, not a hypothesis hidden in the mathematics. -/
namespace TongWorld
open scoped BigOperators Topology
open Filter

noncomputable def boltzmannWeight {I : Type*} (prior E : I → ℝ) (β : ℝ) (i : I) : ℝ :=
  prior i * Real.exp (-β * E i)

noncomputable def thermalMoment {I : Type*} [Fintype I]
    (prior E : I → ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  ∑ i, boltzmannWeight prior E β i * E i ^ k

noncomputable def thermalLaw {I : Type*} [Fintype I]
    (prior E : I → ℝ) (β : ℝ) : I → ℝ := gibbsLaw (boltzmannWeight prior E β)

noncomputable def thermalMean {I : Type*} [Fintype I]
    (prior E : I → ℝ) (β : ℝ) : ℝ :=
  thermalMoment prior E 1 β / thermalMoment prior E 0 β

noncomputable def thermalVariance {I : Type*} [Fintype I]
    (prior E : I → ℝ) (β : ℝ) : ℝ :=
  ∑ i, thermalLaw prior E β i * (E i - thermalMean prior E β) ^ 2

theorem boltzmannWeight_pos {I : Type*} (prior E : I → ℝ) (β : ℝ)
    (hp : ∀ i, 0 < prior i) (i : I) : 0 < boltzmannWeight prior E β i :=
  mul_pos (hp i) (Real.exp_pos _)

theorem thermalPartition_pos {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (β : ℝ) (hp : ∀ i, 0 < prior i) :
    0 < thermalMoment prior E 0 β := by
  simpa [finitePartition, thermalMoment] using
    finitePartition_pos (boltzmannWeight prior E β) (boltzmannWeight_pos prior E β hp)

/-- The resource objective decomposes into expected energy plus relative entropy
against the reference measure. Normalized priors give ordinary KL; this algebra
also holds for any strictly positive unnormalized reference weights. -/
theorem prior_gibbs_variational {I : Type*} [Fintype I] [Nonempty I]
    (prior E q : I → ℝ) (β : ℝ) (hp : ∀ i, 0 < prior i)
    (hqsum : ∑ i, q i = 1) :
    β * (∑ i, q i * E i) + finiteKL q prior =
      finiteKL q (thermalLaw prior E β) - Real.log (thermalMoment prior E 0 β) := by
  have h := gibbs_variational_identity (boltzmannWeight prior E β) q
    (boltzmannWeight_pos prior E β hp) hqsum
  have he : freeEnergy (boltzmannWeight prior E β) q =
      β * (∑ i, q i * E i) + finiteKL q prior := by
    unfold freeEnergy finiteKL
    simp_rw [boltzmannWeight, Real.log_mul (hp _).ne' (Real.exp_pos _).ne', Real.log_exp]
    have ht (i : I) : q i * -(Real.log (prior i) + -β * E i) =
        β * (q i * E i) - q i * Real.log (prior i) := by ring
    simp_rw [ht, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he] at h
  simpa [thermalLaw, thermalMoment, finitePartition] using h

/-- Differentiation of every unnormalized moment, including the partition
function at k = 0. Only finite sums are differentiated. -/
theorem thermalMoment_hasDerivAt {I : Type*} [Fintype I]
    (prior E : I → ℝ) (k : ℕ) (β : ℝ) :
    HasDerivAt (thermalMoment prior E k) (-thermalMoment prior E (k + 1) β) β := by
  have hterm (i : I) :
      HasDerivAt (fun b => boltzmannWeight prior E b i * E i ^ k)
        (-(boltzmannWeight prior E β i * E i ^ (k + 1))) β := by
    have h := ((((hasDerivAt_id β).neg.mul_const (E i)).exp).const_mul (prior i)).mul_const (E i ^ k)
    convert h using 1
    dsimp [boltzmannWeight]
    ring
  have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => hterm i)
  simpa [thermalMoment, Finset.sum_neg_distrib] using h

theorem thermalLaw_moment {I : Type*} [Fintype I]
    (prior E : I → ℝ) (β : ℝ) (k : ℕ) :
    (∑ i, thermalLaw prior E β i * E i ^ k) =
      thermalMoment prior E k β / thermalMoment prior E 0 β := by
  simp [thermalLaw, gibbsLaw, finitePartition, thermalMoment,
    div_mul_eq_mul_div, ← Finset.sum_div]

theorem thermalVariance_expansion {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (β : ℝ) (hp : ∀ i, 0 < prior i) :
    thermalVariance prior E β =
      thermalMoment prior E 2 β / thermalMoment prior E 0 β - thermalMean prior E β ^ 2 := by
  have hsum : ∑ i, thermalLaw prior E β i = 1 :=
    gibbsLaw_sum _ (boltzmannWeight_pos prior E β hp)
  have hmean : (∑ i, thermalLaw prior E β i * E i) = thermalMean prior E β := by
    simpa [thermalMean] using thermalLaw_moment prior E β 1
  have hexpand (i : I) :
      thermalLaw prior E β i * (E i - thermalMean prior E β) ^ 2 =
        thermalLaw prior E β i * E i ^ 2 -
        (2 * thermalMean prior E β) * (thermalLaw prior E β i * E i) +
        thermalMean prior E β ^ 2 * thermalLaw prior E β i := by ring
  unfold thermalVariance
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [thermalLaw_moment, hmean, hsum]
  ring

theorem thermalVariance_nonneg {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (β : ℝ) (hp : ∀ i, 0 < prior i) :
    0 ≤ thermalVariance prior E β := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (gibbsLaw_pos _ (boltzmannWeight_pos prior E β hp) i).le (sq_nonneg _)

/-- Log-partition sensitivity is the negative mean energy. -/
theorem logPartition_hasDerivAt {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (β : ℝ) (hp : ∀ i, 0 < prior i) :
    HasDerivAt (fun b => Real.log (thermalMoment prior E 0 b))
      (-thermalMean prior E β) β := by
  have h := (thermalMoment_hasDerivAt prior E 0 β).log
    (thermalPartition_pos prior E β hp).ne'
  simpa [thermalMean, neg_div] using h

/-- Exact fluctuation-response law: increasing the energy penalty reduces mean
energy at a rate equal to the variance under the current Gibbs law. -/
theorem thermalMean_hasDerivAt {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (β : ℝ) (hp : ∀ i, 0 < prior i) :
    HasDerivAt (thermalMean prior E) (-thermalVariance prior E β) β := by
  have h := (thermalMoment_hasDerivAt prior E 1 β).div
    (thermalMoment_hasDerivAt prior E 0 β) (thermalPartition_pos prior E β hp).ne'
  convert h using 1
  rw [thermalVariance_expansion prior E β hp]
  unfold thermalMean
  field_simp [(thermalPartition_pos prior E β hp).ne']
  ring

/-- The second derivative of log Z is nonnegative variance, with all required
first-derivative identities proved rather than assumed. -/
theorem logPartition_second_derivative {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (β : ℝ) (hp : ∀ i, 0 < prior i) :
    HasDerivAt (fun b => deriv (fun c => Real.log (thermalMoment prior E 0 c)) b)
      (thermalVariance prior E β) β := by
  have hd : (fun b => deriv (fun c => Real.log (thermalMoment prior E 0 c)) b) =
      fun b => -thermalMean prior E b := by
    funext b
    exact (logPartition_hasDerivAt prior E b hp).deriv
  rw [hd]
  simpa using (thermalMean_hasDerivAt prior E β hp).neg

theorem thermalMean_deriv_nonpos {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (β : ℝ) (hp : ∀ i, 0 < prior i) :
    deriv (thermalMean prior E) β ≤ 0 := by
  rw [(thermalMean_hasDerivAt prior E β hp).deriv]
  exact neg_nonpos.mpr (thermalVariance_nonneg prior E β hp)

/-- The prior-relative energy objective has the same unique Gibbs minimizer,
including candidates that assign zero mass to some admissible states. -/
theorem prior_gibbs_unique_minimizer {I : Type*} [Fintype I] [Nonempty I]
    (prior E q : I → ℝ) (β : ℝ) (hp : ∀ i, 0 < prior i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    -Real.log (thermalMoment prior E 0 β) ≤
      β * (∑ i, q i * E i) + finiteKL q prior ∧
    (β * (∑ i, q i * E i) + finiteKL q prior =
      -Real.log (thermalMoment prior E 0 β) ↔ q = thermalLaw prior E β) := by
  rw [prior_gibbs_variational prior E q β hp hqsum]
  have hpos := boltzmannWeight_pos prior E β hp
  have hs : ∑ i, thermalLaw prior E β i = 1 := gibbsLaw_sum _ hpos
  have hn := finiteKL_nonneg q (thermalLaw prior E β) hq (gibbsLaw_pos _ hpos) hqsum hs
  have he := finiteKL_eq_zero_iff q (thermalLaw prior E β) hq (gibbsLaw_pos _ hpos) hqsum hs
  constructor
  · linarith
  · constructor
    · intro h
      apply he.mp
      linarith
    · intro h
      rw [he.mpr h]
      ring

/-- Shannon entropy has the familiar β⟨E⟩ + log Z formula for counting-measure
reference weights. Nonuniform priors require an additional expectation of log prior. -/
theorem thermalEntropy_identity {I : Type*} [Fintype I] [Nonempty I]
    (E : I → ℝ) (β : ℝ) :
    finiteEntropy (thermalLaw (fun _ => 1) E β) =
      β * thermalMean (fun _ => 1) E β + Real.log (thermalMoment (fun _ => 1) E 0 β) := by
  have hp : ∀ _ : I, 0 < (1 : ℝ) := by intro _; norm_num
  have hsum : ∑ i, thermalLaw (fun _ => 1) E β i = 1 :=
    gibbsLaw_sum _ (boltzmannWeight_pos _ E β hp)
  have h := prior_gibbs_variational (fun _ => 1) E
    (thermalLaw (fun _ => 1) E β) β hp hsum
  have hm : (∑ i, thermalLaw (fun _ => 1) E β i * E i) =
      thermalMean (fun _ => 1) E β := by
    simpa [thermalMean] using thermalLaw_moment (fun _ => 1) E β 1
  rw [hm] at h
  simp [finiteKL] at h
  unfold finiteEntropy
  linarith

/-- Entropy decreases under a nonnegative resource penalty at the exact rate
β times the energy variance, for a uniform reference measure. -/
theorem thermalEntropy_hasDerivAt {I : Type*} [Fintype I] [Nonempty I]
    (E : I → ℝ) (β : ℝ) :
    HasDerivAt (fun b => finiteEntropy (thermalLaw (fun _ => 1) E b))
      (-β * thermalVariance (fun _ => 1) E β) β := by
  have hp : ∀ _ : I, 0 < (1 : ℝ) := by intro _; norm_num
  have he : (fun b => finiteEntropy (thermalLaw (fun _ => 1) E b)) =
      fun b => b * thermalMean (fun _ => 1) E b +
        Real.log (thermalMoment (fun _ => 1) E 0 b) := funext (thermalEntropy_identity E)
  rw [he]
  have h := ((hasDerivAt_id β).mul (thermalMean_hasDerivAt (fun _ => 1) E β hp)).add
    (logPartition_hasDerivAt (fun _ => 1) E β hp)
  convert h using 1
  dsimp only [id]
  ring

theorem thermalEntropy_deriv_nonpos {I : Type*} [Fintype I] [Nonempty I]
    (E : I → ℝ) (β : ℝ) (hβ : 0 ≤ β) :
    deriv (fun b => finiteEntropy (thermalLaw (fun _ => 1) E b)) β ≤ 0 := by
  rw [(thermalEntropy_hasDerivAt E β).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
    (thermalVariance_nonneg (fun _ => 1) E β (by intro _; norm_num))

/-- The energy moment generating function is an exact ratio of partition
functions, so exponential tail bounds are computable from the same ensemble. -/
theorem thermal_exponential_moment {I : Type*} [Fintype I]
    (prior E : I → ℝ) (β t : ℝ) :
    (∑ i, thermalLaw prior E β i * Real.exp (t * E i)) =
      thermalMoment prior E 0 (β - t) / thermalMoment prior E 0 β := by
  unfold thermalLaw gibbsLaw finitePartition thermalMoment boltzmannWeight
  simp only [pow_zero, mul_one]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Finite Chernoff bound for any selected subset whose energies exceed a.
The optimizing tilt can be chosen afterwards; t = 0 gives the trivial bound 1. -/
theorem thermal_energy_tail_bound {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (β t a : ℝ) (s : Finset I)
    (hp : ∀ i, 0 < prior i) (ht : 0 ≤ t) (hs : ∀ i ∈ s, a ≤ E i) :
    (∑ i ∈ s, thermalLaw prior E β i) ≤
      Real.exp (-t * a) *
        (thermalMoment prior E 0 (β - t) / thermalMoment prior E 0 β) := by
  classical
  have hp' (i : I) : 0 ≤ thermalLaw prior E β i :=
    (gibbsLaw_pos _ (boltzmannWeight_pos prior E β hp) i).le
  have hb : Real.exp (t * a) * (∑ i ∈ s, thermalLaw prior E β i) ≤
      ∑ i, thermalLaw prior E β i * Real.exp (t * E i) := by
    calc
      _ = ∑ i ∈ s, thermalLaw prior E β i * Real.exp (t * a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i ∈ s, thermalLaw prior E β i * Real.exp (t * E i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs i hi) ht)) (hp' i)
      _ ≤ ∑ i, thermalLaw prior E β i * Real.exp (t * E i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun i _ _ => mul_nonneg (hp' i) (Real.exp_pos _).le)
  rw [thermal_exponential_moment] at hb
  calc
    _ ≤ (thermalMoment prior E 0 (β - t) / thermalMoment prior E 0 β) /
        Real.exp (t * a) := by
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      simpa [mul_comm] using hb
    _ = _ := by rw [neg_mul, Real.exp_neg]; ring

/-- The local response law implies global monotonicity on the whole parameter line. -/
theorem thermalMean_antitone {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (hp : ∀ i, 0 < prior i) : Antitone (thermalMean prior E) :=
  antitone_of_deriv_nonpos
    (fun β => (thermalMean_hasDerivAt prior E β hp).differentiableAt)
    (fun β => thermalMean_deriv_nonpos prior E β hp)

/-- Convexity of log Z follows from the proved nonnegative curvature. -/
theorem logPartition_convex {I : Type*} [Fintype I] [Nonempty I]
    (prior E : I → ℝ) (hp : ∀ i, 0 < prior i) :
    ConvexOn ℝ Set.univ (fun β => Real.log (thermalMoment prior E 0 β)) := by
  apply convexOn_univ_of_deriv2_nonneg
  · intro β
    exact (logPartition_hasDerivAt prior E β hp).differentiableAt
  · intro β
    exact (logPartition_second_derivative prior E β hp).differentiableAt
  · intro β
    change 0 ≤ deriv (fun b => deriv (fun c => Real.log (thermalMoment prior E 0 c)) b) β
    rw [(logPartition_second_derivative prior E β hp).deriv]
    exact thermalVariance_nonneg prior E β hp

/-- A negative extensive score dominates an arbitrary sublinear remainder,
without assuming the remainder itself converges or is uniformly bounded. -/
theorem extensive_exp_vanishes (δ : ℝ) (hδ : δ < 0) (r : ℕ → ℝ)
    (hr : Tendsto (fun n : ℕ => r n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * δ + r n)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => δ + r n / (n : ℝ)) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds.add hr
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := Real.tendsto_exp_atBot.comp (hn.atTop_mul_neg hδ hc)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
  change Real.exp ((n : ℝ) * (δ + r n / (n : ℝ))) = Real.exp ((n : ℝ) * δ + r n)
  apply congrArg Real.exp
  field_simp [hn0]
  ring

/-- Exact relative weights tend to zero under the paper's o(N) assumptions. -/
theorem extensive_score_ratio_vanishes (a b s t : ℝ) (r u : ℕ → ℝ)
    (hst : s < t)
    (hr : Tendsto (fun n : ℕ => r n / (n : ℝ)) atTop (𝓝 0))
    (hu : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (a * Real.exp ((n : ℝ) * s + r n)) /
      (b * Real.exp ((n : ℝ) * t + u n))) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => (r n - u n) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_div, sub_self] using hr.sub hu
  have h := (extensive_exp_vanishes (s - t) (sub_neg.mpr hst) (fun n : ℕ => r n - u n) hd).const_mul (a / b)
  convert h using 1
  · funext n
    have he : (n : ℝ) * (s - t) + (r n - u n) =
        ((n : ℝ) * s + r n) - ((n : ℝ) * t + u n) := by ring
    rw [he, Real.exp_sub]
    ring
  · simp

/-- The normalized mass at a nonzero pivot is exactly one over one plus its
finite competitor ratios, including all finite-size normalization factors. -/
theorem normalize_at_pivot {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (j : I) (hj : w j ≠ 0) :
    normalize w j = 1 / (1 + ∑ i ∈ Finset.univ.erase j, w i / w j) := by
  have hs : ∑ i, w i = w j + ∑ i ∈ Finset.univ.erase j, w i := by
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  simp only [normalize, ← Finset.sum_div]
  rw [hs]
  rw [one_add_div hj, one_div_div]

/-- Full finite-type concentration from positive priors, a unique maximal score,
and arbitrary typewise sublinear remainders. No bounded-remainder surrogate is used. -/
theorem extensive_score_concentration {I : Type*} [Fintype I] [DecidableEq I]
    (prior score : I → ℝ) (remainder : I → ℕ → ℝ) (j : I)
    (hp : ∀ i, 0 < prior i) (hs : ∀ i, i ≠ j → score i < score j)
    (hr : ∀ i, Tendsto (fun n : ℕ => remainder i n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => normalize
      (fun i => prior i * Real.exp ((n : ℝ) * score i + remainder i n)) j)
      atTop (𝓝 1) := by
  have he (n : ℕ) : normalize
      (fun i => prior i * Real.exp ((n : ℝ) * score i + remainder i n)) j =
      1 / (1 + ∑ i ∈ Finset.univ.erase j,
        (prior i * Real.exp ((n : ℝ) * score i + remainder i n)) /
          (prior j * Real.exp ((n : ℝ) * score j + remainder j n))) :=
    normalize_at_pivot _ j (mul_pos (hp j) (Real.exp_pos _)).ne'
  simp_rw [he]
  apply finite_ratio_concentration
  intro i hi
  exact extensive_score_ratio_vanishes (prior i) (prior j) (score i) (score j)
    (remainder i) (remainder j) (hs i (Finset.mem_erase.mp hi).1) (hr i) (hr j)

end TongWorld
