import TongWorld.MatrixFieldCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Admissible metric curves for every compactly supported perturbation

A compactness tube produces a uniform local determinant-sign interval. A
smooth sine reparametrization stays inside that interval and has derivative
one at zero, so every test tensor is realized as an admissible metric tangent. -/
namespace TongWorld
open scoped Topology ContDiff

/-- Uniform local nondegeneracy is derived from compact support and joint
continuity, rather than required for the entire affine parameter line. -/
theorem compact_metric_perturbation_strip {E I : Type*} [TopologicalSpace E]
    [Fintype I] [DecidableEq I] (g h : E → Matrix I I ℝ) (sign : ℝ)
    (hg : Continuous g) (hh : Continuous h) (hcompact : HasCompactSupport h)
    (hpos : ∀ x, 0 < sign * (g x).det) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → ∀ x, 0 < sign * (g x + ε • h x).det := by
  let U : Set (ℝ × E) := {p | 0 < sign * (g p.2 + p.1 • h p.2).det}
  have hcont : Continuous (fun p : ℝ × E => sign * (g p.2 + p.1 • h p.2).det) :=
    continuous_const.mul (((hg.comp continuous_snd).add (continuous_fst.smul
      (hh.comp continuous_snd))).matrix_det)
  have hU : IsOpen U := isOpen_lt continuous_const hcont
  have hsub : ({0} : Set ℝ) ×ˢ tsupport h ⊆ U := by
    rintro ⟨ε,x⟩ ⟨hε,hx⟩
    have hz : ε = 0 := hε
    simpa [U,hz] using hpos x
  obtain ⟨u,v,hu,hv,hzero,hK,huv⟩ := generalized_tube_lemma isCompact_singleton hcompact hU hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hu 0 (hzero (Set.mem_singleton 0))
  refine ⟨δ,hδ,?_⟩
  intro ε hε x
  by_cases hx : x ∈ tsupport h
  · change (ε,x) ∈ U
    apply huv ⟨hball ?_, hK hx⟩
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hε
  · rw [image_eq_zero_of_nmem_tsupport hx, smul_zero, add_zero]
    exact hpos x

noncomputable def saturatedParameter (δ ε : ℝ) : ℝ :=
  (δ/2) * Real.sin ((2/δ)*ε)

theorem saturatedParameter_zero (δ : ℝ) : saturatedParameter δ 0 = 0 := by
  simp [saturatedParameter]

theorem saturatedParameter_bound (δ ε : ℝ) (hδ : 0 < δ) : |saturatedParameter δ ε| < δ := by
  unfold saturatedParameter
  rw [abs_mul, abs_of_pos (by positivity : 0 < δ/2)]
  have he := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((2/δ)*ε)) (by positivity : 0 ≤ δ/2)
  nlinarith

theorem saturatedParameter_hasDerivAt (δ : ℝ) (hδ : δ ≠ 0) :
    HasDerivAt (saturatedParameter δ) 1 0 := by
  have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (2/δ)).sin).const_mul (δ/2)
  convert hd using 1
  simp only [id_eq, mul_zero, Real.cos_zero, one_mul]
  field_simp [hδ]

theorem saturatedParameter_contDiff (δ : ℝ) (k : WithTop ℕ∞) : ContDiff ℝ k (saturatedParameter δ) := by
  unfold saturatedParameter
  exact contDiff_const.mul (contDiff_const.mul contDiff_id).sin

noncomputable def saturatedMetric {E I : Type*} (g h : E → Matrix I I ℝ)
    (δ ε : ℝ) (x : E) : Matrix I I ℝ := g x + saturatedParameter δ ε • h x

/-- Every compactly supported continuous test tensor is the exact tangent of
an everywhere nondegenerate metric curve. Smooth test tensors give smooth
curves by `saturatedMetric_contDiff`. -/
theorem compact_metric_admissible_curve {E I : Type*} [TopologicalSpace E]
    [Fintype I] [DecidableEq I] (g h : E → Matrix I I ℝ) (sign : ℝ)
    (hg : Continuous g) (hh : Continuous h) (hcompact : HasCompactSupport h)
    (hpos : ∀ x, 0 < sign * (g x).det) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ ε x, 0 < sign * (saturatedMetric g h δ ε x).det) ∧
      (∀ x, saturatedMetric g h δ 0 x = g x) ∧
      (∀ x, HasDerivAt (fun ε => saturatedMetric g h δ ε x) (h x) 0) := by
  letI : NormedAddCommGroup (Matrix I I ℝ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix I I ℝ) := Matrix.normedSpace
  obtain ⟨δ,hδ,hstrip⟩ := compact_metric_perturbation_strip g h sign hg hh hcompact hpos
  refine ⟨δ,hδ,(fun ε x => hstrip _ (saturatedParameter_bound δ ε hδ) x),?_,?_⟩
  · intro x
    simp [saturatedMetric,saturatedParameter_zero]
  · intro x
    simpa only [saturatedMetric, one_smul, zero_add] using (hasDerivAt_const (0 : ℝ) (g x)).add
      ((saturatedParameter_hasDerivAt δ hδ.ne').smul_const (h x))

theorem saturatedMetric_contDiff {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E → Matrix I I ℝ) (δ : ℝ) (k : WithTop ℕ∞)
    (hg : ∀ i j, ContDiff ℝ k (fun x => g x i j))
    (hh : ∀ i j, ContDiff ℝ k (fun x => h x i j)) :
    ∀ i j, ContDiff ℝ k (fun p : ℝ × E => saturatedMetric g h δ p.1 p.2 i j) := by
  intro i j
  simp only [saturatedMetric, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((hg i j).comp contDiff_snd).add
    (((saturatedParameter_contDiff δ k).comp contDiff_fst).mul ((hh i j).comp contDiff_snd))

end TongWorld
