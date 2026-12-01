import TongWorld.Selection

/-! # From observer selection to selection of world structure
The observer kernel can include a representation prior, compatibility, and costs.
Marginalization, rather than choosing a single representation, defines world weight.
All sums are finite; the required positivity is explicit. -/
namespace TongWorld
open scoped BigOperators

noncomputable def observerPartition {W R : Type*} [Fintype R]
    (k : W → R → ℝ) (w : W) : ℝ := ∑ r, k w r

noncomputable def observerJoint {W R : Type*} [Fintype W] [Fintype R]
    (μ : W → ℝ) (k : W → R → ℝ) (w : W) (r : R) : ℝ :=
  μ w * k w r / ∑ v, μ v * observerPartition k v

/-- Summing out representations produces a world posterior weighted by its whole
observer partition, not by a hand-picked representation. -/
theorem observer_world_marginal {W R : Type*} [Fintype W] [Fintype R]
    (μ : W → ℝ) (k : W → R → ℝ) (w : W) :
    ∑ r, observerJoint μ k w r =
      normalize (fun v => μ v * observerPartition k v) w := by
  simp only [observerJoint, normalize, observerPartition]
  rw [← Finset.sum_div, ← Finset.mul_sum]

/-- A nonnegative observer kernel and prior with positive evidence define an
actual normalized joint distribution. -/
theorem observer_joint_probability {W R : Type*} [Fintype W] [Fintype R]
    (μ : W → ℝ) (k : W → R → ℝ)
    (hμ : ∀ w, 0 ≤ μ w) (hk : ∀ w r, 0 ≤ k w r)
    (hZ : 0 < ∑ w, μ w * observerPartition k w) :
    (∀ w r, 0 ≤ observerJoint μ k w r) ∧
      ∑ w, ∑ r, observerJoint μ k w r = 1 := by
  constructor
  · intro w r
    exact div_nonneg (mul_nonneg (hμ w) (hk w r)) hZ.le
  · simp_rw [observer_world_marginal]
    exact normalize_sum _ hZ.ne'

noncomputable def ensembleMean {W : Type*} [Fintype W]
    (μ f : W → ℝ) : ℝ := ∑ w, μ w * f w

noncomputable def ensembleCovariance {W : Type*} [Fintype W]
    (μ f g : W → ℝ) : ℝ :=
  ensembleMean μ (fun w => f w * g w) - ensembleMean μ f * ensembleMean μ g

/-- Exact change of every world observable. When μ is a probability law, the
numerator is its ordinary covariance with the observer partition. -/
theorem observer_expectation_shift {W : Type*} [Fintype W]
    (μ z f : W → ℝ) (hZ : ensembleMean μ z ≠ 0) :
    ensembleMean (normalize (fun w => μ w * z w)) f - ensembleMean μ f =
      ensembleCovariance μ f z / ensembleMean μ z := by
  have hm : ensembleMean (normalize (fun w => μ w * z w)) f =
      ensembleMean μ (fun w => f w * z w) / ensembleMean μ z := by
    unfold ensembleMean normalize
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hm, ensembleCovariance]
  field_simp
  ring

/-- Positive covariance is necessary and sufficient for a world observable to
increase after observer conditioning. This does not assume that it increases. -/
theorem observer_improvement_iff {W : Type*} [Fintype W]
    (μ z f : W → ℝ) (hZ : 0 < ensembleMean μ z) :
    ensembleMean μ f < ensembleMean (normalize (fun w => μ w * z w)) f ↔
      0 < ensembleCovariance μ f z := by
  have hs := observer_expectation_shift μ z f hZ.ne'
  rw [← sub_pos, hs]
  exact div_pos_iff_of_pos_right hZ

/-- If worlds have the same observer partition, selection of representations
does not change the world distribution. -/
theorem constant_observer_partition {W : Type*} [Fintype W]
    (μ : W → ℝ) (hμ : ∑ w, μ w = 1) (c : ℝ) (hc : c ≠ 0) :
    normalize (fun w => μ w * c) = μ := by
  funext w
  simp only [normalize, ← Finset.sum_mul, hμ, one_mul]
  exact mul_div_cancel_right₀ (μ w) hc

noncomputable def selectedClassMass (p a b : ℝ) : ℝ :=
  p * a / (p * a + (1 - p) * b)

/-- The increase of a class depends on its conditional mean observer weight,
not on the relative preference between representations inside that class. -/
theorem selected_class_gain (p a b : ℝ)
    (hD : p * a + (1 - p) * b ≠ 0) :
    selectedClassMass p a b - p =
      p * (1 - p) * (a - b) / (p * a + (1 - p) * b) := by
  unfold selectedClassMass
  field_simp
  ring

theorem selected_class_improves_iff (p a b : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hD : 0 < p * a + (1 - p) * b) :
    p < selectedClassMass p a b ↔ b < a := by
  rw [← sub_pos, selected_class_gain p a b hD.ne',
    div_pos_iff_of_pos_right hD]
  have hpp : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp1)
  rw [mul_pos_iff_of_pos_left hpp, sub_pos]

/-- Two worlds can have sharply preferred representations yet equal marginal
weight: the rows (3,1) and (1,3) both sum to four. -/
theorem representation_preference_without_world_selection :
    let μ : Bool → ℝ := fun _ => 1 / 2
    let k : Bool → Bool → ℝ := fun w r => if w = r then 3 else 1
    (∀ w, observerJoint μ k w w = 3 / 8) ∧
      (∀ w, (∑ r, observerJoint μ k w r) = μ w) := by
  norm_num [observerJoint, observerPartition]

/-- A finite-size score gap gives an explicit exponential bound on every
competitor, including a bounded prior ratio and bounded score remainders. -/
theorem extensive_weight_ratio_bound (a b N s t u v A B Δ : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hprior : a / b ≤ A)
    (hN : 0 ≤ N) (hgap : Δ ≤ t - s) (hu : u ≤ B) (hv : -B ≤ v) :
    (a * Real.exp (N * s + u)) / (b * Real.exp (N * t + v)) ≤
      A * Real.exp (2 * B - N * Δ) := by
  have hratio : (a * Real.exp (N * s + u)) / (b * Real.exp (N * t + v)) =
      (a / b) * Real.exp ((N * s + u) - (N * t + v)) := by
    rw [Real.exp_sub]
    ring
  rw [hratio]
  apply mul_le_mul hprior
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hgap hN]
  · exact (Real.exp_pos _).le
  · exact le_trans (div_nonneg ha hb.le) hprior

/-- Finite observer-library multiplicity changes log evidence by at most log
library size relative to the best score (unnormalized counting measure). -/
theorem observer_partition_score_bounds {R : Type*} [Fintype R]
    (s : R → ℝ) (r : R) (N : ℝ) (hN : 0 ≤ N)
    (hmax : ∀ j, s j ≤ s r) :
    Real.exp (N * s r) ≤ (∑ j, Real.exp (N * s j)) ∧
      (∑ j, Real.exp (N * s j)) ≤
        (Fintype.card R : ℝ) * Real.exp (N * s r) := by
  constructor
  · exact Finset.single_le_sum (fun j _ => (Real.exp_pos (N * s j)).le)
      (Finset.mem_univ r)
  · calc
      _ ≤ ∑ _j : R, Real.exp (N * s r) := by
        apply Finset.sum_le_sum
        intro j _
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax j) hN)
      _ = _ := by simp

/-- With a normalized representation prior, multiplicity is already accounted
for. The best score controls the partition between its own prior-weighted term
and the unweighted maximum. -/
theorem prior_weighted_partition_bounds {R : Type*} [Fintype R]
    (ν s : R → ℝ) (r : R) (N : ℝ)
    (hν : ∀ j, 0 ≤ ν j) (hsum : ∑ j, ν j = 1)
    (hN : 0 ≤ N) (hmax : ∀ j, s j ≤ s r) :
    ν r * Real.exp (N * s r) ≤ (∑ j, ν j * Real.exp (N * s j)) ∧
      (∑ j, ν j * Real.exp (N * s j)) ≤ Real.exp (N * s r) := by
  constructor
  · exact Finset.single_le_sum
      (fun j _ => mul_nonneg (hν j) (Real.exp_pos (N * s j)).le)
      (Finset.mem_univ r)
  · calc
      _ ≤ ∑ j, ν j * Real.exp (N * s r) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax j) hN)) (hν j)
      _ = Real.exp (N * s r) := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A uniform score gap gives an explicit finite-system concentration guarantee
for the actual exponential weights, not an assumed bound on posterior ratios. -/
theorem extensive_posterior_deficit {I : Type*} (competitors : Finset I)
    (a score remainder : I → ℝ) (b best v N A B Δ : ℝ)
    (ha : ∀ i ∈ competitors, 0 ≤ a i) (hb : 0 < b)
    (hprior : ∀ i ∈ competitors, a i / b ≤ A)
    (hN : 0 ≤ N) (hgap : ∀ i ∈ competitors, Δ ≤ best - score i)
    (hu : ∀ i ∈ competitors, remainder i ≤ B) (hv : -B ≤ v) :
    1 - 1 / (1 + ∑ i ∈ competitors,
      (a i * Real.exp (N * score i + remainder i)) /
        (b * Real.exp (N * best + v))) ≤
      (competitors.card : ℝ) * A * Real.exp (2 * B - N * Δ) := by
  have h := posterior_deficit_bound competitors
    (fun i => (a i * Real.exp (N * score i + remainder i)) /
      (b * Real.exp (N * best + v))) (A * Real.exp (2 * B - N * Δ))
    (fun i hi => div_nonneg (mul_nonneg (ha i hi) (Real.exp_pos _).le)
      (mul_pos hb (Real.exp_pos _)).le)
    (fun i hi => extensive_weight_ratio_bound (a i) b N (score i) best
      (remainder i) v A B Δ (ha i hi) hb (hprior i hi) hN (hgap i hi) (hu i hi) hv)
  simpa only [mul_assoc] using h

/-- Selection order is stable to uniformly bounded score perturbations whenever
the original margin exceeds twice that bound. -/
theorem score_order_robust (s t s' t' ε : ℝ)
    (hs : |s' - s| ≤ ε) (ht : |t' - t| ≤ ε) (hgap : 2 * ε < t - s) :
    s' < t' := by
  rcases abs_le.mp hs with ⟨hs₁, hs₂⟩
  rcases abs_le.mp ht with ⟨ht₁, ht₂⟩
  linarith

end TongWorld
