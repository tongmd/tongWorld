import TongWorld.ConfigurationLawSelection
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Finite constraint integrals and reflection-positive conditioning -/

namespace TongWorld

open Matrix MeasureTheory
open scoped BigOperators

noncomputable section

/-- Grafting adds an edge from the root of the parent to the root of the child. -/
inductive FiniteTree where
  | leaf
  | graft (parent child : FiniteTree)

def FiniteTree.edges : FiniteTree → ℕ
  | .leaf => 0
  | .graft parent child => parent.edges + (child.edges + 1)

private def rootedTreeIntegral {X : Type*} [Fintype X]
    (K : X → X → ℝ) (μ : X → ℝ) : FiniteTree → X → ℝ
  | .leaf, _ => 1
  | .graft parent child, x =>
      rootedTreeIntegral K μ parent x * ∑ y, K x y * μ y * rootedTreeIntegral K μ child y

def treeIntegral {X : Type*} [Fintype X]
    (K : X → X → ℝ) (μ : X → ℝ) (T : FiniteTree) : ℝ :=
  ∑ x, μ x * rootedTreeIntegral K μ T x

theorem quenched_tree_integral_neutral {X : Type*} [Fintype X]
    (K : X → X → ℝ) (μ : X → ℝ) (p₀ : ℝ) (hμ : ∑ x, μ x = 1)
    (hrow : ∀ x, ∑ y, K x y * μ y = p₀) (T : FiniteTree) :
    treeIntegral K μ T = p₀ ^ T.edges := by
  have hr : ∀ (S : FiniteTree) x, rootedTreeIntegral K μ S x = p₀ ^ S.edges := by
    intro S
    induction S with
    | leaf => simp [rootedTreeIntegral, FiniteTree.edges]
    | graft parent child hp hc =>
      intro x
      simp only [rootedTreeIntegral, FiniteTree.edges, hp, hc]
      rw [← Finset.sum_mul, hrow, pow_add, pow_succ, mul_comm p₀]
  simp only [treeIntegral, hr, ← Finset.sum_mul, hμ, one_mul]

/-- The path sum integrates the destination of each step. The length-zero path
uses the Kronecker delta to impose its endpoints. -/
def constraintPath {X : Type*} [Fintype X] [DecidableEq X]
    (K : X → X → ℝ) (μ : X → ℝ) : ℕ → X → X → ℝ
  | 0, x, y => if x = y then 1 else 0
  | L + 1, x, y => ∑ z, K x z * μ z * constraintPath K μ L z y

def cycleIntegral {X : Type*} [Fintype X] [DecidableEq X]
    (K : X → X → ℝ) (μ : X → ℝ) (L : ℕ) : ℝ :=
  ∑ x, constraintPath K μ L x x

theorem quenched_cycle_integral_eq_trace {X : Type*} [Fintype X] [DecidableEq X]
    (K : X → X → ℝ) (μ : X → ℝ) (L : ℕ) :
    cycleIntegral K μ L = Matrix.trace (Matrix.of (fun x y => K x y * μ y) ^ L) := by
  let M : Matrix X X ℝ := fun x y => K x y * μ y
  have hp : ∀ l x y, constraintPath K μ l x y = (M ^ l) x y := by
    intro l
    induction l with
    | zero => intro x y; simp [constraintPath, Matrix.one_apply]
    | succ l ih =>
      intro x y
      simp only [constraintPath, ih, pow_succ', Matrix.mul_apply, M]
  change (∑ x, constraintPath K μ L x x) = ∑ x, (M ^ L) x x
  exact Finset.sum_congr rfl (fun x _ => hp L x x)

/-- Two kernels with row average one have different length-two cycle integrals. -/
theorem cycle_integral_detects_kernel :
    cycleIntegral (fun i j : Fin 2 => if i = j then 2 else 0) (fun _ => 1/2) 2 = 2 ∧
    cycleIntegral (fun _ _ : Fin 2 => 1) (fun _ => 1/2) 2 = 1 := by
  norm_num [cycleIntegral, constraintPath, Fin.sum_univ_two]

theorem fourier_kernel_annihilates_high_modes {J k : ℕ} (a : Fin J → ℝ) (hk : J < k) :
    fourierOperator a (fun φ => Real.cos ((k : ℝ) * φ)) = 0 ∧
    fourierOperator a (fun φ => Real.sin ((k : ℝ) * φ)) = 0 := by
  have hk₀ : 0 < k := by omega
  have hne (j : Fin J) : j.val + 1 ≠ k := by have := j.isLt; omega
  have hc : Integrable (fun φ => Real.cos ((k : ℝ) * φ)) μ_circle := by
    simpa using circle_cos_weight_integrable (integrable_const 1) k 0
  have hs : Integrable (fun φ => Real.sin ((k : ℝ) * φ)) μ_circle := by
    simpa using circle_sin_weight_integrable (integrable_const 1) k 0
  have hcos : (∫ φ, Real.cos ((k : ℝ) * φ) ∂μ_circle) = 0 := by
    simpa [modeCos] using (circle_uniform_trig_modes hk₀).1
  have hsin : (∫ φ, Real.sin ((k : ℝ) * φ) ∂μ_circle) = 0 := by
    simpa [modeSin] using (circle_uniform_trig_modes hk₀).2
  constructor <;> funext x
  · rw [fourierOperator_eq_modes a hc, hcos]
    have hmode (j : Fin J) :
        modeCos (j.val + 1) (fun φ => Real.cos ((k : ℝ) * φ)) = 0 ∧
        modeSin (j.val + 1) (fun φ => Real.cos ((k : ℝ) * φ)) = 0 := by
      simpa [modeCos, modeSin] using
        And.intro (circle_trigonometric_orthogonality (hne j) 0 0).1
          (circle_trigonometric_orthogonality (hne j) 0 0).2.2
    simp [fun j => (hmode j).1, fun j => (hmode j).2]
  · rw [fourierOperator_eq_modes a hs, hsin]
    have hmode (j : Fin J) :
        modeCos (j.val + 1) (fun φ => Real.sin ((k : ℝ) * φ)) = 0 ∧
        modeSin (j.val + 1) (fun φ => Real.sin ((k : ℝ) * φ)) = 0 := by
      constructor
      · unfold modeCos
        simp_rw [mul_comm (Real.cos _)]
        simpa using (circle_trigonometric_orthogonality (hne j).symm 0 0).2.2
      · simpa [modeSin] using (circle_trigonometric_orthogonality (hne j) 0 0).2.1
    simp [fun j => (hmode j).1, fun j => (hmode j).2]


/-- Every integrable input has an output in a subspace of dimension at most
one constant plus two functions per harmonic. -/
theorem fourier_operator_finite_rank {J : ℕ} (a : Fin J → ℝ) :
    ∃ V : Submodule ℝ (ℝ → ℝ), Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ 2*J+1 ∧
      ∀ ρ : ℝ → ℝ, Integrable ρ μ_circle → fourierOperator a ρ ∈ V := by
  let basis : Option (Fin J ⊕ Fin J) → ℝ → ℝ
    | none => 1
    | some (.inl j) => fun x => Real.cos (↑(j.val+1) * x)
    | some (.inr j) => fun x => Real.sin (↑(j.val+1) * x)
  let V := Submodule.span ℝ (Set.range basis)
  have hf : Module.Finite ℝ V := Module.Finite.span_of_finite _ (Set.finite_range _)
  refine ⟨V, hf, ?_, fun ρ hρ => ?_⟩
  · have hr := (finrank_range_le_card (R := ℝ) basis)
    simpa [V, two_mul, add_assoc, add_comm, add_left_comm] using hr
  · have hmem (i : Option (Fin J ⊕ Fin J)) : basis i ∈ V :=
      Submodule.subset_span (Set.mem_range_self i)
    let C := (∫ x, ρ x ∂μ_circle) • basis none
    let F (j : Fin J) := a j • (modeCos (j.val+1) ρ • basis (some (.inl j)) +
      modeSin (j.val+1) ρ • basis (some (.inr j)))
    have hV : (1/2 : ℝ) • (C + ∑ j, F j) ∈ V :=
      V.smul_mem _ (V.add_mem (V.smul_mem _ (hmem none)) (V.sum_mem fun j _ =>
        V.smul_mem _ (V.add_mem (V.smul_mem _ (hmem (some (.inl j))))
          (V.smul_mem _ (hmem (some (.inr j)))))))
    convert hV using 1
    ext x
    rw [fourierOperator_eq_modes a hρ]
    simp [C, F, basis, Finset.sum_apply, mul_assoc, mul_add]

def hadamard {X : Type*} (P W : Matrix X X ℝ) : Matrix X X ℝ :=
  fun i j => P i j * W i j

def IsRPProbMatrix {X : Type*} [Fintype X] (P : Matrix X X ℝ) : Prop :=
  P.PosSemidef ∧ (∀ i j, 0 ≤ P i j) ∧ ∑ i, ∑ j, P i j = 1

theorem gram_observer_weight_psd {X A : Type*} [Fintype X] [Fintype A]
    (w : A → X → ℝ) (W : Matrix X X ℝ)
    (hW : ∀ i j, W i j = ∑ a, w a i * w a j) : W.PosSemidef := by
  let B : Matrix A X ℝ := w
  have h : W = Bᴴ * B := by
    ext i j
    simpa [Matrix.mul_apply, B] using hW i j
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self B

theorem psd_weight_preserves_reflection_positivity {X : Type*} [Fintype X] [DecidableEq X]
    {P W : Matrix X X ℝ} (hP : P.PosSemidef) (hW : W.PosSemidef) :
    (hadamard P W).PosSemidef := by
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hP
  obtain ⟨D, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hW
  apply gram_observer_weight_psd (A := X × X) (fun a i => B a.2 i * D a.1 i)
  intro i j
  simp only [hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

private theorem psd_nonneg_smul {X : Type*} [Fintype X] {P : Matrix X X ℝ}
    (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • P).PosSemidef := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    have h := congr_fun (congr_fun hP.1 j) i
    simpa [Matrix.conjTranspose_apply] using congrArg (c * ·) h.symm
  · simpa only [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul] using
      mul_nonneg hc (hP.2 v)

theorem normalized_psd_weight_preserves_reflection_positivity {X : Type*}
    [Fintype X] [DecidableEq X] {P W : Matrix X X ℝ}
    (hP : IsRPProbMatrix P) (hW : W.PosSemidef) (hn : ∀ i j, 0 ≤ W i j)
    (hZ : 0 < ∑ i, ∑ j, P i j * W i j) :
    IsRPProbMatrix ((1 / (∑ i, ∑ j, P i j * W i j)) • hadamard P W) := by
  refine ⟨psd_nonneg_smul (psd_weight_preserves_reflection_positivity hP.1 hW)
    (by positivity), fun i j => ?_, ?_⟩
  · exact mul_nonneg (by positivity) (mul_nonneg (hP.2.1 i j) (hn i j))
  · simp only [Matrix.smul_apply, smul_eq_mul, hadamard, ← Finset.mul_sum]
    exact one_div_mul_cancel hZ.ne'

private theorem uniform_rp {X : Type*} [Fintype X] [Nonempty X] :
    IsRPProbMatrix (fun _ _ => (1 / (Fintype.card X : ℝ) ^ 2) : Matrix X X ℝ) := by
  have hd : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine ⟨gram_observer_weight_psd (A := Unit) (fun _ _ => 1 / (Fintype.card X : ℝ))
    _ (fun i j => by simp [div_mul_div_comm] <;> congr 1 <;> ring), fun _ _ => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  <;> ring

theorem psd_weight_necessary_for_all_rp {X : Type*} [Fintype X] [Nonempty X]
    (W : Matrix X X ℝ) (h : ∀ P, IsRPProbMatrix P → (hadamard P W).PosSemidef) :
    W.PosSemidef := by
  have hd : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hp := psd_nonneg_smul (h _ uniform_rp) (sq_nonneg (Fintype.card X : ℝ))
  convert hp using 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, hadamard]
  field_simp

theorem non_psd_weight_breaks_reflection_positivity :
    let P : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 4
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    IsRPProbMatrix P ∧ ¬(hadamard P W).PosSemidef ∧
      dotProduct ![1, -1] (hadamard P W *ᵥ ![1, -1]) = -(1 / 2) := by
  dsimp only
  have hp : IsRPProbMatrix (fun _ _ => 1 / 4 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ)^2 = 4 by norm_num] using
      (uniform_rp (X := Fin 2))
  have hv : dotProduct ![1, -1]
      (hadamard (fun _ _ => 1 / 4) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
        *ᵥ ![1, -1]) = -(1 / 2) := by
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hadamard]
  refine ⟨hp, fun h => ?_, hv⟩
  have hn := h.2 (![1, -1] : Fin 2 → ℝ)
  rw [star_trivial, hv] at hn
  norm_num at hn

end

end TongWorld
