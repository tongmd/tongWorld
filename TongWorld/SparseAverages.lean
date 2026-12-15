import TongWorld.SparseMaclaurin
import TongWorld.SparseSamplingBound
import TongWorld.SparsePressureTransfer

/-! # Integrating finite graph averages against the angular law -/

noncomputable section
namespace TongWorld
open MeasureTheory Filter

theorem integral_finiteMean {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} (F : I → Ω → ℝ) (hi : ∀ i, Integrable (F i) μ) :
    Integrable (fun θ => finiteMean (fun i => F i θ)) μ ∧
    (∫ θ, finiteMean (fun i => F i θ) ∂μ) = finiteMean (fun i => ∫ θ, F i θ ∂μ) := by
  unfold finiteMean
  exact ⟨(integrable_finset_sum _ fun i _ => hi i).const_mul _, by
    rw [integral_const_mul, integral_finset_sum _ fun i _ => hi i]⟩

variable {n M j : ℕ} {γ b : ℝ}

theorem mean_shiftedWeight_lower (hγ : 0 ≤ γ) (hM : (M:ℝ) ≤ γ*n)
    (hn : 4*(1+2*γ) ≤ (n:ℝ)) (hb : 0 ≤ b) (hb' : b ≤ 1) (j : ℕ) (θ : Fin n → ℝ) :
    Real.exp (-4*γ*(1+2*γ)) * harmonicWeight j M b θ ≤
      finiteMean (fun G : CircleGraphEnsemble n M => shiftedWeight G.val j b θ) := by
  have hp : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  exact sparse_sampling_lower hγ hM hn (le_add_of_nonneg_right
    (mul_nonneg hb (harmonicPower_mem j θ).1)) (shiftedEdge j b θ)
    (fun e => (shiftedEdge_mem hb hb' j θ e).1) (fun e => (shiftedEdge_mem hb hb' j θ e).2)
    (shiftedEdge_sum_bounds hp j hb hb' θ).1

theorem mean_shiftedPartition_upper (hn : 0 < n) (hb : 0 ≤ b) (hb' : b ≤ 1) (j : ℕ) :
    finiteMean (fun G : CircleGraphEnsemble n M => shiftedPartition G.val j b) ≤
      ∫ θ, harmonicWeight j M b θ ∂circleProduct n := by
  obtain ⟨hi,he⟩ := integral_finiteMean
    (fun G : CircleGraphEnsemble n M => shiftedWeight G.val j b)
    (fun G => shiftedWeight_integrable hb hb' G.val j)
  unfold shiftedPartition
  rw [← he]
  exact integral_mono hi (harmonicWeight_integrable n j M hb)
    (sparse_maclaurin hn hb hb' j)

theorem mean_shiftedPartition_lower (hγ : 0 ≤ γ) (hM : (M:ℝ) ≤ γ*n)
    (hn : 4*(1+2*γ) ≤ (n:ℝ)) (hb : 0 ≤ b) (hb' : b ≤ 1) (j : ℕ) :
    Real.exp (-4*γ*(1+2*γ)) * (∫ θ, harmonicWeight j M b θ ∂circleProduct n) ≤
      finiteMean (fun G : CircleGraphEnsemble n M => shiftedPartition G.val j b) := by
  obtain ⟨hi,he⟩ := integral_finiteMean
    (fun G : CircleGraphEnsemble n M => shiftedWeight G.val j b)
    (fun G => shiftedWeight_integrable hb hb' G.val j)
  unfold shiftedPartition
  rw [← he, ← integral_const_mul]
  exact integral_mono ((harmonicWeight_integrable n j M hb).const_mul _) hi
    (mean_shiftedWeight_lower hγ hM hn hb hb' j)

def graphGibbs (E : Finset (CircleGraphEdge n)) (j : ℕ) (b : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ θ, f θ * shiftedWeight E j b θ ∂circleProduct n) / shiftedPartition E j b

theorem graphGibbs_eq (E : Finset (CircleGraphEdge n)) (j : ℕ) (b : ℝ) (f : (Fin n → ℝ) → ℝ) :
    graphGibbs E j b f =
      (∫ θ, f θ * ∏ e ∈ E, circleEdgeKernel j b (θ e.1.1) (θ e.1.2) ∂circleProduct n) /
        circleGraphPartition E j b := by
  rw [graphGibbs, shiftedPartition_eq]
  conv_rhs => rw [← mul_div_mul_left _ _ (show (2:ℝ)^E.card ≠ 0 by positivity), ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only [shiftedWeight]
  rw [mul_left_comm ((2:ℝ)^E.card), ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact congrArg (f θ * ·) (Finset.prod_congr rfl fun e _ => by
    unfold shiftedEdge circleEdgeKernel
    ring)

theorem average_gibbs_upper (hn : 0 < n) (hb : 0 ≤ b) (hb' : b ≤ 1) (j : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : Integrable f (circleProduct n)) (hf0 : ∀ θ, 0 ≤ f θ) :
    finiteMean (fun G : CircleGraphEnsemble n M => graphGibbs G.val j b f) ≤
      ∫ θ, f θ * harmonicWeight j M b θ ∂circleProduct n := by
  let F (G : CircleGraphEnsemble n M) (θ : Fin n → ℝ) := f θ * shiftedWeight G.val j b θ
  have hi (G) : Integrable (F G) (circleProduct n) := by
    refine (hf.const_mul (2^G.val.card : ℝ)).mono'
      (hf.aestronglyMeasurable.mul (shiftedWeight_integrable hb hb' G.val j).aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    obtain ⟨hp,hu⟩ := shiftedWeight_mem hb hb' G.val j θ
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf0 θ) hp),mul_comm]
    exact mul_le_mul_of_nonneg_right hu (hf0 θ)
  have hi' : Integrable (fun θ => f θ * harmonicWeight j M b θ) (circleProduct n) := by
    refine (hf.const_mul ((1+b)^M)).mono'
      (hf.aestronglyMeasurable.mul (harmonicWeight_integrable n j M hb).aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    have h := harmonicPower_mem j θ
    have hp := mul_nonneg hb h.1
    dsimp only [harmonicWeight]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf0 θ) (by positivity)),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left h.2 hb]) _) (hf0 θ)
  obtain ⟨hiF,he⟩ := integral_finiteMean F hi
  refine le_trans (b := finiteMean (fun G => ∫ θ, F G θ ∂circleProduct n)) ?_ ?_
  · refine finiteMean_mono fun G => div_le_self ?_ (shiftedPartition_ge_one G.val j hb)
    exact integral_nonneg fun θ => mul_nonneg (hf0 θ) (shiftedWeight_mem hb hb' G.val j θ).1
  rw [← he]
  refine integral_mono hiF hi' fun θ => ?_
  dsimp only [F]
  rw [finiteMean_const_mul]
  exact mul_le_mul_of_nonneg_left (sparse_maclaurin hn hb hb' j θ) (hf0 θ)

end TongWorld
end
