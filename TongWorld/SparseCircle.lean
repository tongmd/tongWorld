import TongWorld.QuenchedGraphSelection
import TongWorld.FourierFlowConservation
import TongWorld.ContinuousLawSelectionLimits

/-! # Simple graphs with a pure angular harmonic

The shift by 2 per edge leaves the conditional Gibbs probabilities unchanged.
The constant flow gives a pointwise lower bound on the shifted partition,
including at the endpoint b = 1 where an edge weight may vanish.
-/

noncomputable section
namespace TongWorld
open MeasureTheory Filter
open scoped Classical

theorem hetero_shift_ge_one {n : ℕ} {A : Type*} [Fintype A] (E : A → Fin n × Fin n)
    (j : A → ℕ) (b : A → ℝ) (hb : ∀ e, 0 ≤ b e) :
    1 ≤ 2 ^ Fintype.card A * heteroPartition n E j b := by
  rw [fourier_flow_conservation_theorem]
  let F (s : A → Fin 3) :=
    if ∀ v, flowDiv E j s v = 0 then ∏ e, FourierFlow.modeWeight (b e) (charge (s e)) else 0
  have hnon (s : A → Fin 3) : 0 ≤ F s := by
    unfold F
    split
    · refine Finset.prod_nonneg fun e _ => ?_
      unfold FourierFlow.modeWeight
      split_ifs <;> linarith only [hb e]
    · exact le_rfl
  have hz : F (fun _ => 1) = 1 := by
    simp [F,flowDiv,charge,FourierFlow.modeWeight]
  exact hz.ge.trans (Finset.single_le_sum (f := F) (fun s _ => hnon s)
    (Finset.mem_univ (fun _ => 1)))

variable {n M : ℕ}

def harmonicPower (j : ℕ) (θ : Fin n → ℝ) : ℝ :=
  orderParamSq fun i => (j:ℝ) * θ i

theorem harmonicPower_mem (j : ℕ) (θ : Fin n → ℝ) :
    harmonicPower j θ ∈ Set.Icc (0:ℝ) 1 := orderParamSq_mem_Icc _

theorem harmonicPower_continuous (j : ℕ) :
    Continuous (harmonicPower (n := n) j) := by
  unfold harmonicPower orderParamSq
  fun_prop

def shiftedEdge (j : ℕ) (b : ℝ) (θ : Fin n → ℝ) (e : CircleGraphEdge n) : ℝ :=
  1 + b * Real.cos ((j:ℝ) * (θ e.val.1 - θ e.val.2))

def shiftedWeight (E : Finset (CircleGraphEdge n)) (j : ℕ) (b : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∏ e ∈ E, shiftedEdge j b θ e

def shiftedPartition (E : Finset (CircleGraphEdge n)) (j : ℕ) (b : ℝ) : ℝ :=
  ∫ θ, shiftedWeight E j b θ ∂circleProduct n

theorem shiftedPartition_eq (E : Finset (CircleGraphEdge n)) (j : ℕ) (b : ℝ) :
    shiftedPartition E j b = 2^E.card * circleGraphPartition E j b := by
  unfold shiftedPartition circleGraphPartition
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only [shiftedWeight]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by unfold shiftedEdge circleEdgeKernel; ring

theorem shiftedPartition_ge_one (E : Finset (CircleGraphEdge n)) (j : ℕ)
    {b : ℝ} (hb : 0 ≤ b) : 1 ≤ shiftedPartition E j b := by
  have h := hetero_shift_ge_one (n := n) (fun e : E => e.val.val) (fun _ => j) (fun _ => b)
    (fun _ => hb)
  rw [shiftedPartition_eq]
  rw [Fintype.card_coe] at h
  have heq : heteroPartition n (fun e : E => e.val.val) (fun _ => j) (fun _ => b) =
      circleGraphPartition E j b := by
    unfold heteroPartition circleGraphPartition
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    exact Finset.prod_coe_sort E (fun e => circleEdgeKernel j b (θ e.val.1) (θ e.val.2))
  rwa [heq] at h

theorem circleGraphPartition_pos_inclusive (E : Finset (CircleGraphEdge n))
    (j : ℕ) {b : ℝ} (hb : 0 ≤ b) : 0 < circleGraphPartition E j b := by
  have h := shiftedPartition_ge_one E j hb
  rw [shiftedPartition_eq] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)

variable {j : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
include hb hb'

theorem shiftedEdge_mem (j : ℕ) (θ : Fin n → ℝ) (e : CircleGraphEdge n) :
    shiftedEdge j b θ e ∈ Set.Icc (0:ℝ) 2 := by
  unfold shiftedEdge
  have h := mul_le_mul_of_nonneg_left (Real.cos_le_one
    ((j:ℝ) * (θ e.val.1 - θ e.val.2))) hb
  have h' := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos
    ((j:ℝ) * (θ e.val.1 - θ e.val.2))) hb
  constructor <;> linarith

theorem shiftedWeight_mem (E : Finset (CircleGraphEdge n)) (j : ℕ) (θ : Fin n → ℝ) :
    shiftedWeight E j b θ ∈ Set.Icc (0:ℝ) (2^E.card) := by
  have h := shiftedEdge_mem hb hb' j θ
  refine ⟨Finset.prod_nonneg fun e _ => (h e).1,?_⟩
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun e _ => (h e).1) (fun e _ => (h e).2)

theorem shiftedWeight_integrable (E : Finset (CircleGraphEdge n)) (j : ℕ) :
    Integrable (shiftedWeight E j b) (circleProduct n) := by
  have hc : Continuous (shiftedWeight E j b) := by
    unfold shiftedWeight shiftedEdge
    fun_prop
  exact (integrable_const ((2:ℝ)^E.card)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun θ => by
      obtain ⟨h,h'⟩ := shiftedWeight_mem hb hb' E j θ
      rwa [Real.norm_eq_abs,abs_of_nonneg h])

end TongWorld
end
