import TongWorld.ConfigurationLawSelection
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen

/-! # Finite-volume selection of pure harmonics

For product Haar inputs, a probability mixture of distinct harmonics has strictly
smaller partition function than any pure harmonic when both sizes are at least two.
The proof uses the equality case of finite Jensen and a positive-measure neighborhood
of a configuration with just one nonzero angle.
-/

namespace TongWorld

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

noncomputable section

/-- Pure empirical compatibility in the angular convention of pureHarmonicPartition. -/
def empiricalHarmonic {n : ℕ} (j : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 + orderParam (fun i => (j : ℝ) * x i / 2) ^ 2) / 2

/-- Partition function for a probability mixture. Index j denotes frequency j.val + 1. -/
def mixedHarmonicPartition {J : ℕ} (a : Fin J → ℝ) (n N : ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, (∑ j, a j * empiricalHarmonic (j.val + 1) x) ^ N ∂circleProduct n

private theorem empiricalHarmonic_continuous {n : ℕ} (j : ℕ) :
    Continuous (fun x : Fin n → ℝ => empiricalHarmonic j x) := by
  unfold empiricalHarmonic orderParam nematicCos nematicSin
  fun_prop

private theorem empiricalHarmonic_bounds {n : ℕ} (j : ℕ) (x : Fin n → ℝ) :
    0 ≤ empiricalHarmonic j x ∧ empiricalHarmonic j x ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := orderParam_bounds (fun i => (j : ℝ) * x i / 2)
  unfold empiricalHarmonic
  exact ⟨by positivity, by nlinarith⟩

private theorem empiricalHarmonic_one_angle {n : ℕ} (b : Fin n) (t : ℝ) (j : ℕ) :
    empiricalHarmonic j (fun i => if i = b then t else 0) =
      (1 + (1 / (n : ℝ)) ^ 2 *
        (((n : ℝ) - 1) ^ 2 + 1 + 2 * ((n : ℝ) - 1) * Real.cos (j * t))) / 2 := by
  have hc (i : Fin n) : Real.cos (2 * ((j : ℝ) * (if i = b then t else 0) / 2)) =
      1 + (if i = b then Real.cos (j * t) - 1 else 0) := by
    split_ifs <;> simp [show 2 * ((j : ℝ) * t / 2) = j * t by ring]
  have hs (i : Fin n) : Real.sin (2 * ((j : ℝ) * (if i = b then t else 0) / 2)) =
      (if i = b then Real.sin (j * t) else 0) := by
    split_ifs <;> simp [show 2 * ((j : ℝ) * t / 2) = j * t by ring]
  unfold empiricalHarmonic orderParam nematicCos nematicSin
  rw [Real.sq_sqrt (by positivity)]
  simp only [hc, hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  linear_combination (1 / (n : ℝ)) ^ 2 / 2 * Real.sin_sq_add_cos_sq (j * t)

private theorem empiricalHarmonic_separate {n j k : ℕ} (hn : 2 ≤ n) (hjk : j < k) :
    ∃ x : Fin n → ℝ, (∀ i, x i ∈ Icc 0 Real.pi) ∧
      empiricalHarmonic k x < empiricalHarmonic j x := by
  let b : Fin n := ⟨0, by omega⟩
  let t := Real.pi / (k : ℝ)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkp : 0 < (k : ℝ) := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hkt : (k : ℝ) * t = Real.pi := by unfold t; field_simp
  have htp : t ≤ Real.pi := by nlinarith
  refine ⟨fun i => if i = b then t else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨ht.le, htp⟩
    · exact ⟨le_rfl, Real.pi_pos.le⟩
  rw [empiricalHarmonic_one_angle, empiricalHarmonic_one_angle]
  have hlt : (j : ℝ) * t < k * t :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hjk) ht
  have hcos := Real.strictAntiOn_cos
    (show (j : ℝ) * t ∈ Icc 0 Real.pi from ⟨by positivity, hlt.le.trans hkt.le⟩)
    (show (k : ℝ) * t ∈ Icc 0 Real.pi from ⟨by positivity, hkt.le⟩) hlt
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hd : 0 < (n : ℝ) - 1 := sub_pos.mpr hn'
  have hnr : (0 : ℝ) < n := by linarith
  exact div_lt_div_of_pos_right (add_lt_add_left
    (mul_lt_mul_of_pos_left (add_lt_add_left
      (mul_lt_mul_of_pos_left hcos (by positivity)) _) (by positivity)) _) (by norm_num)

-- Our circle representative is (0, 2π]. At the endpoint 0 we use a one-sided interval.
private theorem circle_ball_pos_of_mem {x ε : ℝ} (hx : x ∈ Icc 0 Real.pi)
    (hε : 0 < ε) : 0 < μ_circle (Metric.ball x ε) := by
  let b := min (x + ε / 2) (2 * Real.pi)
  have hb : x < b := lt_min (by linarith) (by linarith [hx.2, Real.pi_pos])
  have hsub : Ioc x b ⊆ Ioc 0 (2 * Real.pi) :=
    fun _ hy => ⟨hx.1.trans_lt hy.1, hy.2.trans (min_le_right _ _)⟩
  have hball : Ioc x b ⊆ Metric.ball x ε := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
    have hy' : y ≤ x + ε / 2 := hy.2.trans (min_le_left _ _)
    linarith
  refine lt_of_lt_of_le ?_ (measure_mono hball)
  rw [μ_circle, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub, Real.volume_Ioc, smul_eq_mul]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * Real.pi))).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)).ne')

private theorem circleProduct_integral_strict {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f (circleProduct n)) (hgi : Integrable g (circleProduct n))
    (hle : ∀ x, f x ≤ g x) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc 0 Real.pi)
    (hlt : f x < g x) :
    (∫ y, f y ∂circleProduct n) < ∫ y, g y ∂circleProduct n := by
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp (isOpen_lt hf hg) x hlt
  have hsub : Metric.ball x ε ⊆ Function.support (fun y => g y - f y) :=
    fun _ hy => (sub_pos.mpr (hs hy)).ne'
  rw [← sub_pos, ← integral_sub hgi hfi]
  apply (integral_pos_iff_support_of_nonneg (fun y => sub_nonneg.mpr (hle y)) (hgi.sub hfi)).mpr
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [circleProduct, ball_pi x hε, Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (circle_ball_pos_of_mem (hx i) hε).ne')

private theorem empiricalHarmonic_integrable (n j N : ℕ) :
    Integrable (fun x : Fin n → ℝ => empiricalHarmonic j x ^ N) (circleProduct n) := by
  refine (integrable_const (1 : ℝ)).mono'
    ((empiricalHarmonic_continuous j).pow N).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  obtain ⟨h₀, h₁⟩ := empiricalHarmonic_bounds j x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ N)]
  exact pow_le_one₀ h₀ h₁

private theorem harmonic_average_partition {J : ℕ} {a : Fin J → ℝ}
    (ha : ∑ j, a j = 1) (n N : ℕ) :
    (∫ x : Fin n → ℝ, ∑ j, a j * empiricalHarmonic (j.val + 1) x ^ N ∂circleProduct n) =
      pureHarmonicPartition n 1 N := by
  rw [integral_finset_sum _ (fun j _ =>
    (empiricalHarmonic_integrable n (j.val + 1) N).const_mul (a j))]
  simp_rw [integral_const_mul]
  change (∑ j, a j * pureHarmonicPartition n (j.val + 1) N) = _
  simp_rw [pure_harmonic_partition_function_degeneracy n N (Nat.succ_pos _)]
  rw [← Finset.sum_mul, ha, one_mul]

/-- A genuine mixture loses strictly to each pure harmonic at finite volume.
Weights outside the two specified indices may vanish. -/
theorem mixed_harmonic_partition_lt_pure {J n N : ℕ} {a : Fin J → ℝ}
    (ha₀ : ∀ j, 0 ≤ a j) (ha : ∑ j, a j = 1)
    (hn : 2 ≤ n) (hN : 2 ≤ N)
    (hmix : ∃ i j : Fin J, i < j ∧ 0 < a i ∧ 0 < a j)
    {k : ℕ} (hk : 0 < k) :
    mixedHarmonicPartition a n N < pureHarmonicPartition n k N := by
  let p (x : Fin n → ℝ) (j : Fin J) := empiricalHarmonic (j.val + 1) x
  let f (x : Fin n → ℝ) := (∑ j, a j * p x j) ^ N
  let g (x : Fin n → ℝ) := ∑ j, a j * p x j ^ N
  have hf : Continuous f := by
    unfold f p empiricalHarmonic orderParam nematicCos nematicSin
    fun_prop
  have hg : Continuous g := by
    unfold g p empiricalHarmonic orderParam nematicCos nematicSin
    fun_prop
  have hw : ∀ j ∈ Finset.univ, 0 ≤ a j := fun j _ => ha₀ j
  have hmem (x) : ∀ j ∈ Finset.univ, p x j ∈ Ici (0 : ℝ) :=
    fun j _ => (empiricalHarmonic_bounds (j.val + 1) x).1
  have hle (x) : f x ≤ g x := by
    simpa only [smul_eq_mul] using
      (strictConvexOn_pow hN).convexOn.map_sum_le hw ha (hmem x)
  have hfi : Integrable f (circleProduct n) := by
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h₀ : 0 ≤ ∑ j, a j * p x j :=
      Finset.sum_nonneg fun j hj => mul_nonneg (ha₀ j) (hmem x j hj)
    have h₁ : (∑ j, a j * p x j) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum ?_) ha.le
      exact fun j _ => mul_le_of_le_one_right (ha₀ j) (empiricalHarmonic_bounds _ x).2
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ N)]
    exact pow_le_one₀ h₀ h₁
  have hgi : Integrable g (circleProduct n) :=
    integrable_finset_sum Finset.univ fun j _ =>
      (empiricalHarmonic_integrable n (j.val + 1) N).const_mul (a j)
  obtain ⟨i, j, hij, hi, hj⟩ := hmix
  obtain ⟨x, hx, hsep⟩ := empiricalHarmonic_separate hn
    (show i.val + 1 < j.val + 1 by omega)
  rw [pure_harmonic_partition_function_degeneracy n N hk, ← harmonic_average_partition ha n N]
  refine circleProduct_integral_strict hf hg hfi hgi hle hx (lt_of_le_of_ne (hle x) ?_)
  intro heq
  have he := ((strictConvexOn_pow hN).map_sum_eq_iff' hw ha (hmem x)).mp
    (by simpa only [smul_eq_mul] using heq)
  exact hsep.ne ((he j (Finset.mem_univ _) hj.ne').trans (he i (Finset.mem_univ _) hi.ne').symm)

private theorem harmonic_vertex_or_pair {J : ℕ} {a : Fin J → ℝ}
    (ha₀ : ∀ j, 0 ≤ a j) (ha : ∑ j, a j = 1) :
    (∃ i, a = Pi.single i 1) ∨ (∃ i j : Fin J, i < j ∧ 0 < a i ∧ 0 < a j) := by
  by_cases hm : ∃ i j : Fin J, i < j ∧ 0 < a i ∧ 0 < a j
  · exact Or.inr hm
  have hpos : ∃ i, 0 < a i := by
    by_contra! h
    have hz := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => (h i).antisymm (ha₀ i))
    exact one_ne_zero (ha.symm.trans hz)
  obtain ⟨i, hi⟩ := hpos
  have hz (j) (hj : j ≠ i) : a j = 0 := by
    by_contra h
    have hpos' := (ha₀ j).lt_of_ne (Ne.symm h)
    rcases lt_or_gt_of_ne hj with hji | hij
    · exact hm ⟨j, i, hji, hpos', hi⟩
    · exact hm ⟨i, j, hij, hi, hpos'⟩
  left
  refine ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same, ← ha]
    exact (Finset.sum_eq_single i (fun k _ hk => hz k hk)
      (fun h => (h (Finset.mem_univ i)).elim)).symm
  · rw [Pi.single_eq_of_ne hj, hz j hj]

private theorem empiricalHarmonic_small {n : ℕ} (hn : n ≤ 1) (j : ℕ) (x : Fin n → ℝ) :
    empiricalHarmonic j x = empiricalHarmonic 1 x := by
  interval_cases n
  · simp [empiricalHarmonic, orderParam, nematicCos, nematicSin]
  · have hx : x = (fun i => if i = 0 then x 0 else 0) := by
      funext i
      simp [Subsingleton.elim i 0]
    rw [hx, empiricalHarmonic_one_angle, empiricalHarmonic_one_angle]
    simp

/-- Exact equality cases, including exponent zero and the empty configuration.
For n,N ≥ 2 the maximizers on the probability simplex are exactly its vertices. -/
theorem mixed_harmonic_partition_classification {J n N : ℕ} {a : Fin J → ℝ}
    (ha₀ : ∀ j, 0 ≤ a j) (ha : ∑ j, a j = 1) {k : ℕ} (hk : 0 < k) :
    mixedHarmonicPartition a n N ≤ pureHarmonicPartition n k N ∧
      (mixedHarmonicPartition a n N = pureHarmonicPartition n k N ↔
        n ≤ 1 ∨ N ≤ 1 ∨ ∃ i, a = Pi.single i 1) := by
  rw [pure_harmonic_partition_function_degeneracy n N hk]
  by_cases hc : n ≤ 1 ∨ N ≤ 1 ∨ ∃ i, a = Pi.single i 1
  · have he : mixedHarmonicPartition a n N = pureHarmonicPartition n 1 N := by
      rcases hc with hn | hN | ⟨i, rfl⟩
      · unfold mixedHarmonicPartition
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        simp_rw [empiricalHarmonic_small hn, ← Finset.sum_mul, ha, one_mul]
        rfl
      · rw [← harmonic_average_partition ha n N, mixedHarmonicPartition]
        interval_cases N <;> simp [ha]
      · rw [← pure_harmonic_partition_function_degeneracy n N (Nat.succ_pos i.val)]
        simp [mixedHarmonicPartition, Pi.single_apply, pureHarmonicPartition, empiricalHarmonic]
    exact ⟨he.le, iff_of_true he hc⟩
  · have hm := (harmonic_vertex_or_pair ha₀ ha).resolve_left (fun h => hc (.inr (.inr h)))
    have hn : 2 ≤ n := by by_contra! h; exact hc (.inl (by omega))
    have hN : 2 ≤ N := by by_contra! h; exact hc (.inr (.inl (by omega)))
    have hlt := mixed_harmonic_partition_lt_pure ha₀ ha hn hN hm Nat.one_pos
    exact ⟨hlt.le, iff_of_false hlt.ne hc⟩

/-- The empirical mixture used in the partition is the pair average of the original
Fourier kernel. Both diagonal and off-diagonal terms are included. -/
theorem mixed_harmonic_empirical_identity {J n : ℕ} {a : Fin J → ℝ}
    (ha : ∑ j, a j = 1) (hn : 0 < n) (x : Fin n → ℝ) :
    (1 / (n : ℝ)^2) * ∑ i, ∑ k, fourierKernel a (x i) (x k) =
      ∑ j, a j * empiricalHarmonic (j.val + 1) x := by
  let p (j : Fin J) (i : Fin n) := ((j.val + 1 : ℕ) : ℝ) * x i / 2
  have hpair (i k : Fin n) : fourierKernel a (x i) (x k) =
      ∑ j, a j * overlapK (p j i) (p j k) := by
    calc
      _ = (1 / 2) * ((∑ j, a j) +
          ∑ j, a j * Real.cos (((j.val + 1 : ℕ) : ℝ) * (x i - x k))) := by rw [ha]; rfl
      _ = _ := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show ((j.val + 1 : ℕ) : ℝ) * (x i - x k) = 2 * (p j i - p j k)
            by dsimp [p]; ring, Real.cos_two_mul, overlapK]
        ring
  have hswap (i : Fin n) : (∑ k, ∑ j, a j * overlapK (p j i) (p j k)) =
      ∑ j, ∑ k, a j * overlapK (p j i) (p j k) := Finset.sum_comm
  simp_rw [hpair, hswap]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [mul_left_comm]
  change a j * avgCompatibility (p j) = _
  rw [overlap_compatibility_identity hn]
  rfl

end

end TongWorld
