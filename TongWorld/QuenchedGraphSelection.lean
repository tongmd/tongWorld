import TongWorld.ObserverReflectionPositivity
import Mathlib.Analysis.Convex.Jensen

namespace TongWorld

open MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

open private integral_cos_integer from TongWorld.ConfigurationLawSelection

def circleEdgeKernel (j : ℕ) (b θ φ : ℝ) : ℝ :=
  (1 + b * Real.cos ((j : ℝ) * (θ - φ))) / 2

private def circleRootedTreeIntegral (j : ℕ) (b : ℝ) : FiniteTree → ℝ → ℝ
  | .leaf, _ => 1
  | .graft parent child, x =>
    circleRootedTreeIntegral j b parent x *
      ∫ y, circleEdgeKernel j b x y * circleRootedTreeIntegral j b child y ∂μ_circle

def circleTreeIntegral (j : ℕ) (b : ℝ) (T : FiniteTree) : ℝ :=
  ∫ x, circleRootedTreeIntegral j b T x ∂μ_circle

private def circleCosine (j : ℕ) (x y : ℝ) : ℝ :=
  Real.cos ((j : ℝ) * (x - y))

private theorem circleCosine_symm (j : ℕ) (x y : ℝ) : circleCosine j x y = circleCosine j y x := by
  unfold circleCosine
  rw [← Real.cos_neg]
  congr 1
  ring

private theorem circleCosine_integrable (j : ℕ) (y : ℝ) :
    Integrable (fun x => circleCosine j x y) μ_circle := by
  simpa [circleCosine, mul_sub] using
    circle_cos_weight_integrable (integrable_const 1) j ((j : ℝ) * y)

private theorem circleCosine_integral {j : ℕ} (hj : 0 < j) (y : ℝ) :
    ∫ x, circleCosine j x y ∂μ_circle = 0 := by
  simpa [circleCosine, mul_sub] using
    integral_cos_integer (k := j) (by exact_mod_cast hj.ne') ((j : ℝ) * y)

private theorem circleCosine_product_integral {j : ℕ} (hj : 0 < j) (x y : ℝ) :
    ∫ z, circleCosine j z x * circleCosine j z y ∂μ_circle = circleCosine j x y / 2 := by
  let k : ℤ := 2 * (j : ℤ)
  let ψ : ℝ := (j : ℝ) * (x + y)
  have hi : Integrable (fun z => Real.cos ((k : ℝ) * z - ψ)) μ_circle := by
    simpa using circle_cos_weight_integrable (integrable_const 1) (k : ℝ) ψ
  have he : (fun z => circleCosine j z x * circleCosine j z y) =
      fun z => (Real.cos ((k : ℝ) * z - ψ) + circleCosine j x y) / 2 := by
    funext z
    unfold circleCosine
    
    have h₁ : (j : ℝ) * (z-x) + j * (z-y) = (k : ℝ) * z - ψ := by
      dsimp [k, ψ]
      push_cast
      ring
    have h₂ : (j : ℝ) * (z-x) - j * (z-y) = -(j * (x-y)) := by ring
    rw [← h₁, ← Real.cos_neg ((j : ℝ) * (x-y)), ← h₂, Real.cos_add, Real.cos_sub]
    ring
  rw [he, integral_div, integral_add hi (integrable_const _),
    integral_cos_integer (show k ≠ 0 by dsimp [k]; omega)]
  simp

private theorem circleEdge_convolution {j : ℕ} (hj : 0 < j) (b A C x y : ℝ) :
    (∫ z, circleEdgeKernel j b x z * (A + C * circleCosine j z y) ∂μ_circle) =
      A / 2 + (b / 4) * C * circleCosine j x y := by
  have hx := circleCosine_integrable j x
  have hy := circleCosine_integrable j y
  have hxy : Integrable (fun z => circleCosine j z x * circleCosine j z y) μ_circle := by
    have hi := circle_cos_weight_integrable hy j ((j : ℝ) * x)
    convert hi using 1
    funext z
    simp only [circleCosine, mul_sub]
  have he : (fun z => circleEdgeKernel j b x z * (A + C * circleCosine j z y)) =
      fun z => ((A / 2 + (C / 2) * circleCosine j z y) +
        (b * A / 2) * circleCosine j z x) +
        (b * C / 2) * (circleCosine j z x * circleCosine j z y) := by
    funext z
    change (1 + b * circleCosine j x z) / 2 * _ = _
    rw [circleCosine_symm j x z]
    ring
  rw [he]
  have h₁ : Integrable (fun z => A/2 + C/2 * circleCosine j z y) μ_circle :=
    (integrable_const _).add (hy.const_mul _)
  have h₂ : Integrable (fun z => A/2 + C/2 * circleCosine j z y + b*A/2 * circleCosine j z x) μ_circle :=
    h₁.add (hx.const_mul _)
  rw [integral_add h₂ (hxy.const_mul _), integral_add h₁ (hx.const_mul _),
    integral_add (integrable_const _) (hy.const_mul _)]
  simp only [integral_const_mul, circleCosine_integral hj, circleCosine_product_integral hj,
    integral_const, measureReal_univ_eq_one, one_smul, mul_zero, add_zero]
  ring

private theorem rootedTreeIntegral_exact {j : ℕ} (hj : 0 < j) (b : ℝ) (T : FiniteTree) :
    ∀ x, circleRootedTreeIntegral j b T x = (1/2 : ℝ) ^ T.edges := by
  induction T with
  | leaf => simp [circleRootedTreeIntegral, FiniteTree.edges]
  | graft parent child hp hc =>
    intro x
    simp only [circleRootedTreeIntegral, FiniteTree.edges, hp, hc]
    have he := circleEdge_convolution hj b ((1/2 : ℝ) ^ child.edges) 0 x 0
    simp only [zero_mul, add_zero, mul_zero] at he
    rw [he, pow_add, pow_succ]
    ring

theorem continuous_quenched_tree_neutral {j : ℕ} (hj : 0 < j) (b : ℝ) (T : FiniteTree) :
    circleTreeIntegral j b T = (1/2 : ℝ) ^ T.edges := by
  simp [circleTreeIntegral, rootedTreeIntegral_exact hj]

private def circlePathKernel (j : ℕ) (b : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => circleEdgeKernel j b x y
  | k+1, x, y => ∫ z, circleEdgeKernel j b x z * circlePathKernel j b k z y ∂μ_circle

def circleCycleIntegral (j : ℕ) (b : ℝ) (L : ℕ) : ℝ :=
  ∫ x, circlePathKernel j b (L-1) x x ∂μ_circle

private theorem circlePathKernel_exact {j : ℕ} (hj : 0 < j) (b : ℝ) (k : ℕ) (x y : ℝ) :
    circlePathKernel j b k x y =
      (1/2 : ℝ) ^ (k+1) + 2 * (b/4) ^ (k+1) * circleCosine j x y := by
  induction k generalizing x with
  | zero => simp [circlePathKernel, circleEdgeKernel, circleCosine]; ring
  | succ k ih =>
    simp only [circlePathKernel, ih]
    rw [circleEdge_convolution hj, pow_succ (1/2 : ℝ) (k+1), pow_succ (b/4) (k+1)]
    ring

theorem continuous_cycle_partition_exact {j L : ℕ} (hj : 0 < j) (hL : 1 ≤ L) (b : ℝ) :
    circleCycleIntegral j b L = (1/2 : ℝ) ^ L * (1 + 2 * (b/2) ^ L) := by
  have he : L - 1 + 1 = L := by omega
  simp only [circleCycleIntegral, circlePathKernel_exact hj, he, circleCosine, sub_self,
    mul_zero, Real.cos_zero, mul_one, integral_const, measureReal_univ_eq_one, one_smul]
  rw [mul_add, mul_one, mul_left_comm, ← mul_pow]
  congr 3
  ring

theorem continuous_cycle_pure_harmonic_degeneracy {j₁ j₂ L : ℕ} (h₁ : 0 < j₁) (h₂ : 0 < j₂)
    (hL : 1 ≤ L) (b : ℝ) : circleCycleIntegral j₁ b L = circleCycleIntegral j₂ b L := by
  rw [continuous_cycle_partition_exact h₁ hL, continuous_cycle_partition_exact h₂ hL]

theorem continuous_cycle_strict_excess_over_tree {j L : ℕ} (hj : 0 < j) (hL : 1 ≤ L)
    {b : ℝ} (hb : 0 < b) : (1/2 : ℝ) ^ L < circleCycleIntegral j b L := by
  rw [continuous_cycle_partition_exact hj hL, mul_add, mul_one]
  exact lt_add_of_pos_right _ (by positivity)

private def circleChainKernel (j : ℕ) (b : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => circleCosine j x y
  | k+1, x, y => ∫ z, 2 * (circleEdgeKernel j b x z *
    circleChainKernel j b k z y) ∂μ_circle

def circleChainTwoPoint (j : ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  ∫ x, circleChainKernel j b k x x ∂μ_circle

private theorem circleChainKernel_exact {j : ℕ} (hj : 0 < j) (b : ℝ) (k : ℕ) (x y : ℝ) :
    circleChainKernel j b k x y = (b/2) ^ k * circleCosine j x y := by
  induction k generalizing x with
  | zero => simp [circleChainKernel]
  | succ k ih =>
    simp only [circleChainKernel, ih, integral_const_mul]
    have he := circleEdge_convolution hj b 0 ((b/2)^k) x y
    simp only [zero_div, zero_add] at he
    rw [he, pow_succ]
    ring

theorem continuous_tree_two_point_exact {j : ℕ} (hj : 0 < j) (b : ℝ) (k : ℕ) :
    circleChainTwoPoint j b k = (b/2) ^ k := by
  simp [circleChainTwoPoint, circleChainKernel_exact hj, circleCosine]

theorem continuous_normalized_graft_neutral {j : ℕ} (hj : 0 < j) (b : ℝ)
    (T : FiniteTree) (x : ℝ) :
    (∫ y, 2 * (circleEdgeKernel j b x y * circleRootedTreeIntegral j b T y) ∂μ_circle) /
      (1/2 : ℝ) ^ T.edges = 1 := by
  simp only [rootedTreeIntegral_exact hj, integral_const_mul]
  have he := circleEdge_convolution hj b ((1/2 : ℝ)^T.edges) 0 x 0
  simp only [zero_mul, add_zero, mul_zero] at he
  rw [he]
  field_simp
  <;> ring

private def normalizedCircleBranch (j : ℕ) (b : ℝ) (T : FiniteTree) (x : ℝ) : ℝ :=
  (∫ y, 2 * (circleEdgeKernel j b x y * circleRootedTreeIntegral j b T y) ∂μ_circle) /
    (1/2 : ℝ)^T.edges

private def circleGraftedChainKernel (j : ℕ) (b : ℝ) :
    (k : ℕ) → (Fin (k+1) → FiniteTree) → ℝ → ℝ → ℝ
  | 0, trees, x, y => normalizedCircleBranch j b (trees 0) x * circleCosine j x y
  | k+1, trees, x, y => normalizedCircleBranch j b (trees 0) x *
    ∫ z, 2 * (circleEdgeKernel j b x z *
      circleGraftedChainKernel j b k (fun i => trees i.succ) z y) ∂μ_circle

def circleGraftedChainTwoPoint (j : ℕ) (b : ℝ) (k : ℕ) (trees : Fin (k+1) → FiniteTree) : ℝ :=
  ∫ x, circleGraftedChainKernel j b k trees x x ∂μ_circle

theorem continuous_tree_two_point_graft_invariance {j : ℕ} (hj : 0 < j) (b : ℝ)
    (k : ℕ) (trees : Fin (k+1) → FiniteTree) :
    circleGraftedChainTwoPoint j b k trees = circleChainTwoPoint j b k := by
  have hbranch (T : FiniteTree) (x : ℝ) : normalizedCircleBranch j b T x = 1 :=
    continuous_normalized_graft_neutral hj b T x
  have he : ∀ (ℓ : ℕ) (τ : Fin (ℓ+1) → FiniteTree) (x y : ℝ),
      circleGraftedChainKernel j b ℓ τ x y = circleChainKernel j b ℓ x y := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro τ x y
      simp only [circleGraftedChainKernel, circleChainKernel, hbranch, one_mul]
    | succ ℓ ih =>
      intro τ x y
      simp only [circleGraftedChainKernel, circleChainKernel, hbranch, one_mul, ih]
  simp [circleGraftedChainTwoPoint, circleChainTwoPoint, he]

def betheSusceptibility (B b : ℝ) : ℝ := ∑' ℓ : ℕ, (B * (b / 2)) ^ ℓ

theorem bethe_susceptibility_threshold {B b : ℝ} (hB : 0 ≤ B) (hb : 0 < b) :
    HasSum (fun ℓ : ℕ => (B * (b / 2)) ^ ℓ) (1 - B * b / 2)⁻¹ ↔ B * b < 2 := by
  have hq : 0 ≤ B * (b / 2) := by positivity
  constructor
  · intro h
    have hlt := summable_geometric_iff_norm_lt_one.mp h.summable
    rw [Real.norm_eq_abs, abs_of_nonneg hq] at hlt
    linarith only [hlt]
  · intro h
    have hlt : B * (b / 2) < 1 := by linarith only [h]
    simpa [mul_div_assoc] using (hasSum_geometric_of_lt_one hq hlt)

theorem er_quenched_threshold_eq_annealed {γ b : ℝ} (hγ : 0 ≤ γ) (hb : 0 < b) :
    HasSum (fun ℓ : ℕ => ((2 * γ) * (b / 2)) ^ ℓ) (1 - γ * b)⁻¹ ↔ γ < 1 / b := by
  have he : (2 * γ) * b / 2 = γ * b := by ring
  rw [← he, bethe_susceptibility_threshold (by positivity) hb, lt_div_iff₀ hb]
  constructor <;> intro h <;> linarith only [h]

theorem regular_quenched_threshold_shift {d b : ℝ} (hd : 1 ≤ d) (hb : 0 < b) :
    (HasSum (fun ℓ : ℕ => ((d - 1) * (b / 2)) ^ ℓ) (1 - (d-1) * b / 2)⁻¹ ↔
      d / 2 < 1 / b + 1 / 2) ∧ 1 / b < 1 / b + 1/2 := by
  refine ⟨?_, by linarith⟩
  rw [bethe_susceptibility_threshold (sub_nonneg.mpr hd) hb]
  have he : d / 2 < 1 / b + 1 / 2 ↔ d - 1 < 2 / b := by
    constructor <;> intro h <;> linarith only [h, show 2 / b = 2 * (1 / b) by ring]
  rw [he, lt_div_iff₀ hb]

theorem er_bethe_susceptibility {γ b : ℝ} (hγ : 0 ≤ γ) (hb : 0 < b)
    (hsub : γ < 1/b) : betheSusceptibility (2*γ) b = (1-γ*b)⁻¹ :=
  ((er_quenched_threshold_eq_annealed hγ hb).mpr hsub).tsum_eq

theorem regular_bethe_susceptibility_diverges {d b : ℝ} (hd : 1 ≤ d) (hb : 0 < b)
    (hcrit : 1/b + 1/2 ≤ d/2) :
    ¬ Summable (fun ℓ : ℕ => ((d-1)*(b/2))^ℓ) := by
  intro hs
  have hq := summable_geometric_iff_norm_lt_one.mp hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hd) (by positivity))] at hq
  have hsub : (d-1)*b < 2 := by linarith only [hq]
  have hsum := (bethe_susceptibility_threshold (sub_nonneg.mpr hd) hb).mpr hsub
  exact (not_lt_of_ge hcrit) ((regular_quenched_threshold_shift hd hb).1.mp hsum)

theorem strict_matched_jensen_on_nonconstant_ensemble {G : Type*} [Fintype G]
    (Z : G → ℝ) (hZ : ∀ g, 0 < Z g) (hne : ∃ g h, Z g ≠ Z h) :
    (1 / (Fintype.card G : ℝ)) * (∑ g, Real.log (Z g)) <
      Real.log ((1 / (Fintype.card G : ℝ)) * ∑ g, Z g) := by
  obtain ⟨g, h, hgh⟩ := hne
  letI : Nonempty G := ⟨g⟩
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hj := strictConcaveOn_log_Ioi.lt_map_sum
    (t := Finset.univ) (w := fun _ : G => (1 / (Fintype.card G : ℝ))) (p := Z)
    (fun _ _ => by positivity)
    (by simp [hcard.ne'])
    (fun i _ => hZ i)
    ⟨g, Finset.mem_univ _, h, Finset.mem_univ _, hgh⟩
  simpa [smul_eq_mul, ← Finset.mul_sum] using hj

theorem strict_matched_jensen_with_path_triangle {G : Type*} [Fintype G]
    (Z : G → ℝ) (hZ : ∀ g, 0 < Z g) {b : ℝ} (hb : 0 < b) {j : ℕ} (hj : 0 < j)
    (path triangle : G) (hp : Z path = (1/2 : ℝ)^3)
    (ht : Z triangle = circleCycleIntegral j b 3) :
    (1 / (Fintype.card G : ℝ)) * (∑ g, Real.log (Z g)) <
      Real.log ((1 / (Fintype.card G : ℝ)) * ∑ g, Z g) := by
  apply strict_matched_jensen_on_nonconstant_ensemble Z hZ
  exact ⟨path, triangle, by rw [hp, ht]; exact (continuous_cycle_strict_excess_over_tree hj (by decide) hb).ne⟩

/-- The increasing pair represents an unordered edge without loops. -/
abbrev CircleGraphEdge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- Uniform sampling of this finite type is the labeled simple graph ensemble G(n,M). -/
abbrev CircleGraphEnsemble (n M : ℕ) := {E : Finset (CircleGraphEdge n) // E.card = M}

def circleGraphPartition {n : ℕ} (E : Finset (CircleGraphEdge n)) (j : ℕ) (b : ℝ) : ℝ :=
  ∫ θ, ∏ e ∈ E, circleEdgeKernel j b (θ e.1.1) (θ e.1.2) ∂circleProduct n

private theorem circleEdgeKernel_bounds (j : ℕ) {b : ℝ} (hb : 0 ≤ b) (x y : ℝ) :
    (1-b)/2 ≤ circleEdgeKernel j b x y ∧ circleEdgeKernel j b x y ≤ (1+b)/2 := by
  unfold circleEdgeKernel
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((j : ℝ) * (x-y))) hb]
  · linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one ((j : ℝ) * (x-y))) hb]

theorem circleGraphPartition_pos {n : ℕ} (E : Finset (CircleGraphEdge n)) (j : ℕ)
    {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1) : 0 < circleGraphPartition E j b := by
  have hbase : 0 < (1-b)/2 := by linarith
  let w (θ : Fin n → ℝ) := ∏ e ∈ E, circleEdgeKernel j b (θ e.1.1) (θ e.1.2)
  have hp (θ : Fin n → ℝ) : ((1-b)/2)^E.card ≤ w θ := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hbase.le) (fun _ _ => (circleEdgeKernel_bounds j hb₀ _ _).1)
  have hq (θ : Fin n → ℝ) : w θ ≤ ((1+b)/2)^E.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hbase.le.trans (circleEdgeKernel_bounds j hb₀ _ _).1)
      (fun _ _ => (circleEdgeKernel_bounds j hb₀ _ _).2)
  have hw : Continuous w := by
    unfold w
    apply continuous_finset_prod
    intro e _
    unfold circleEdgeKernel
    fun_prop
  have hi : Integrable w (circleProduct n) :=
    ⟨hw.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := ((1+b)/2)^E.card)
      (Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((pow_nonneg hbase.le _).trans (hp θ))]
        exact hq θ)⟩
  have h := integral_mono (integrable_const (((1-b)/2)^E.card)) hi hp
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  exact (pow_pos hbase _).trans_le h

open private circleProduct_integral_cons continuous_finCons from TongWorld.ConfigurationLawSelection

private def circleIteratedIntegral : (n : ℕ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f => ∫ x, circleIteratedIntegral n (fun θ => f (Fin.cons x θ)) ∂μ_circle

private theorem circleIteratedIntegral_const (n : ℕ) (a : ℝ) :
    circleIteratedIntegral n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [circleIteratedIntegral, ih]

private theorem circleProduct_eq_iterated (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) {C : ℝ} (hC : ∀ θ, ‖f θ‖ ≤ C) :
    (∫ θ, f θ ∂circleProduct n) = circleIteratedIntegral n f := by
  induction n with
  | zero =>
    have he : f = fun _ => f Fin.elim0 := by
      funext θ
      congr 1
      exact Subsingleton.elim _ _
    rw [he]
    simp [circleIteratedIntegral]
  | succ n ih =>
    rw [circleProduct_integral_cons hf hC, circleIteratedIntegral]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => ih _ (hf.comp
      ((continuous_finCons n).comp (continuous_const.prodMk continuous_id))) (fun _ => hC _)

private theorem circleEdge_row {j : ℕ} (hj : 0 < j) (b x : ℝ) :
    ∫ y, circleEdgeKernel j b x y ∂μ_circle = 1/2 := by
  simpa using circleEdge_convolution hj b 1 0 x 0

private abbrev vertexOne (n : ℕ) : Fin (n+4) := (0 : Fin (n+3)).succ
private abbrev vertexTwo (n : ℕ) : Fin (n+4) := (0 : Fin (n+2)).succ.succ
private abbrev vertexThree (n : ℕ) : Fin (n+4) := (0 : Fin (n+1)).succ.succ.succ

private def edge01 (n : ℕ) : CircleGraphEdge (n+4) := ⟨(0,vertexOne n), by change (0 : ℕ) < 1; decide⟩
private def edge12 (n : ℕ) : CircleGraphEdge (n+4) :=
  ⟨(vertexOne n,vertexTwo n), by change (1 : ℕ) < 2; decide⟩
private def edge23 (n : ℕ) : CircleGraphEdge (n+4) :=
  ⟨(vertexTwo n,vertexThree n), by change (2 : ℕ) < 3; decide⟩
private def edge02 (n : ℕ) : CircleGraphEdge (n+4) := ⟨(0,vertexTwo n), by change (0 : ℕ) < 2; decide⟩

private def pathEdges (n : ℕ) : Finset (CircleGraphEdge (n+4)) :=
  {edge01 n, edge12 n, edge23 n}

private def triangleEdges (n : ℕ) : Finset (CircleGraphEdge (n+4)) :=
  {edge01 n, edge12 n, edge02 n}

private theorem pathEdges_distinct (n : ℕ) :
    edge01 n ≠ edge12 n ∧ edge01 n ≠ edge23 n ∧ edge12 n ≠ edge23 n := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have he := congrArg (fun e : CircleGraphEdge (n+4) => e.1.1.val) h <;>
    norm_num [edge01, edge12, edge23] at he

private theorem triangleEdges_distinct (n : ℕ) :
    edge01 n ≠ edge12 n ∧ edge01 n ≠ edge02 n ∧ edge12 n ≠ edge02 n := by
  refine ⟨(pathEdges_distinct n).1, ?_, ?_⟩
  · intro h
    have he := congrArg (fun e : CircleGraphEdge (n+4) => e.1.2.val) h
    norm_num [edge01, edge02] at he
  · intro h
    have he := congrArg (fun e : CircleGraphEdge (n+4) => e.1.1.val) h
    norm_num [edge12, edge02] at he

private theorem graph_prod_three {α : Type*} [DecidableEq α] {i j k : α}
    (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) (f : α → ℝ) :
    (∏ e ∈ ({i,j,k} : Finset α), f e) = f i * (f j * f k) := by
  rw [Finset.prod_insert (by simp [h.1, h.2.1]), Finset.prod_insert (by simp [h.2.2]),
    Finset.prod_singleton]

private theorem circleGraph_fubini {n : ℕ} (E : Finset (CircleGraphEdge n)) (j : ℕ)
    {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    circleGraphPartition E j b =
    circleIteratedIntegral n (fun θ => ∏ e ∈ E, circleEdgeKernel j b (θ e.1.1) (θ e.1.2)) := by
  apply circleProduct_eq_iterated (C := ((1+b)/2)^E.card)
  · apply continuous_finset_prod
    intro e _
    unfold circleEdgeKernel
    fun_prop
  · intro θ
    have h₀ (e : CircleGraphEdge n) : 0 ≤ circleEdgeKernel j b (θ e.1.1) (θ e.1.2) :=
      (by linarith : 0 ≤ (1-b)/2).trans (circleEdgeKernel_bounds j hb₀ _ _).1
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => h₀ _), ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => h₀ _) (fun _ _ => (circleEdgeKernel_bounds j hb₀ _ _).2)

private theorem pathEdges_count (n : ℕ) : (pathEdges n).card = 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := pathEdges_distinct n
  simp [pathEdges, Finset.card_insert_of_not_mem, h₁, h₂, h₃]

private theorem triangleEdges_count (n : ℕ) : (triangleEdges n).card = 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := triangleEdges_distinct n
  simp [triangleEdges, Finset.card_insert_of_not_mem, h₁, h₂, h₃]

private theorem circle_path_witness (n : ℕ) {j : ℕ} (hj : 0 < j) {b : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) : circleGraphPartition (pathEdges n) j b = (1/2 : ℝ)^3 := by
  rw [circleGraph_fubini _ _ hb₀ hb₁]
  simp only [pathEdges, graph_prod_three (pathEdges_distinct n)]
  simp only [circleIteratedIntegral, edge01, edge12, edge23, Fin.cons_zero, Fin.cons_succ, circleIteratedIntegral_const]
  simp only [integral_const_mul, circleEdge_row hj]
  simp only [← mul_assoc, integral_mul_const, circleEdge_row hj, integral_const,
    measureReal_univ_eq_one, one_smul]
  norm_num

private theorem circle_triangle_witness (n : ℕ) {j : ℕ} {b : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) : circleGraphPartition (triangleEdges n) j b =
      circleCycleIntegral j b 3 := by
  rw [circleGraph_fubini _ _ hb₀ hb₁]
  simp only [triangleEdges, graph_prod_three (triangleEdges_distinct n)]
  simp only [circleIteratedIntegral, edge01, edge12, edge02, Fin.cons_zero, Fin.cons_succ, circleIteratedIntegral_const,
    integral_const, measureReal_univ_eq_one, one_smul]
  simp only [circleCycleIntegral, show 3 - 1 = 1 + 1 by decide, circlePathKernel]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (∫ z, circleEdgeKernel j b x y * (circleEdgeKernel j b y z *
    circleEdgeKernel j b x z) ∂μ_circle) =
    circleEdgeKernel j b x y * (∫ z, circleEdgeKernel j b y z * circleEdgeKernel j b z x ∂μ_circle)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have he : circleEdgeKernel j b x z = circleEdgeKernel j b z x := by
    change (1+b*circleCosine j x z)/2 = (1+b*circleCosine j z x)/2
    rw [circleCosine_symm j x z]
  simpa only [he]

set_option maxHeartbeats 1000000 in
theorem strict_matched_jensen_Gn3 (n : ℕ) {j : ℕ} (hj : 0 < j) {b : ℝ}
    (hb : 0 < b) (hb₁ : b < 1) :
    let G := CircleGraphEnsemble (n+4) 3
    let Z := fun g : G => circleGraphPartition g.1 j b
    (1 / (Fintype.card G : ℝ)) * (∑ g, Real.log (Z g)) <
      Real.log ((1 / (Fintype.card G : ℝ)) * ∑ g, Z g) := by
  exact strict_matched_jensen_with_path_triangle (G := CircleGraphEnsemble (n+4) 3)
    (fun g => circleGraphPartition g.1 j b) (fun g => circleGraphPartition_pos g.1 j hb.le hb₁)
    hb hj ⟨pathEdges n, pathEdges_count n⟩ ⟨triangleEdges n, triangleEdges_count n⟩
    (circle_path_witness n hj hb.le hb₁) (circle_triangle_witness n hb.le hb₁)

end
end TongWorld
