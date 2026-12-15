import TongWorld.ObserverSample
import TongWorld.ObserverSubgrid

/-!
# Subgrid laws and monotonicity for samples with row, column and cell inputs

The chosen rows, columns and cells jointly use distinct coordinates. The
same argument includes kernels which ignore the last input.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace TongWorld.ObserverExtension

variable {I J A B Ω Y D : Type*}

/-- Select the row and column coordinates together with all cells of their product. -/
def sampleEmbedding (e : A ↪ I) (f : B ↪ J) : SampleIndex A B ↪ SampleIndex I J :=
  e.sumMap (f.sumMap (e.prodMap f))

theorem sampleArray_restrict (W : Ω → Ω → Ω → Y) (e : A ↪ I) (f : B ↪ J)
    (x : SampleIndex I J → Ω) :
    sampleArray W (fun k => x (sampleEmbedding e f k)) =
      fun u v => sampleArray W x (e u) (f v) := rfl

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The law of an arbitrary subarray without repeated rows or columns is
exactly the law of a fresh array of the corresponding dimensions. -/
theorem sampleArray_law [MeasurableSpace Y] [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (e : A ↪ I) (f : B ↪ J) :
    (Measure.pi (fun _ : SampleIndex I J => μ)).map
      (fun x => fun u v => sampleArray W x (e u) (f v)) =
    (Measure.pi (fun _ : SampleIndex A B => μ)).map (sampleArray W) := by
  have hm := sampleArray_measurable (I := A) (J := B) W hW
  have hp := iid_projection μ (sampleEmbedding e f)
  rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  rfl

variable (loss : Y → D → ℝ) (K : Type*) (W : Ω → Ω → Ω → Y)

/-- A common interface for countable readouts and continuous readout models. -/
def SampleIntegrable : Prop :=
  ∀ r c : ℕ, 0 < r → 0 < c → Integrable (sampleOptimum loss K W)
    (Measure.pi (fun _ : SampleIndex (Fin r) (Fin c) => μ))

/-- The supremum over all nonempty finite rectangles. -/
def sampleLimit : ℝ :=
  ⨆ p : ℕ × ℕ, sampleMean (Fin (p.1+1)) (Fin (p.2+1)) μ loss K W

variable [Nonempty D] [Nonempty K]
    (hbound : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)

include hbound in
theorem sampleIntegrable_of_measurable
    (hf : ∀ r c : ℕ, 0 < r → 0 < c →
      Measurable (sampleOptimum (I := Fin r) (J := Fin c) loss K W)) :
    SampleIntegrable μ loss K W := by
  intro r c hr hc
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero c := ⟨hc.ne'⟩
  exact sampleOptimum_integrable_of_measurable μ loss K W (hf r c hr hc) hbound

section Integrable

variable (hint : SampleIntegrable μ loss K W)
include hbound hint

/-- The expected optimal empirical loss increases weakly when either side
of the sample grows. All three families of independent inputs are resampled. -/
theorem sampleMean_mono_of_integrable {a b r c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (har : a ≤ r) (hbc : b ≤ c) :
    sampleMean (Fin a) (Fin b) μ loss K W ≤ sampleMean (Fin r) (Fin c) μ loss K W :=
  optimum_iid_subgrid_mono μ loss K (fun y d => (hbound y d).1)
    ha hb har hbc (sampleArray W) (sampleArray W) (hint a b ha hb)
    (hint r c (ha.trans_le har) (hb.trans_le hbc))
    sampleEmbedding (fun _ _ _ _ _ => rfl)

theorem sampleMean_mem_of_integrable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sampleMean (Fin a) (Fin b) μ loss K W ∈ Set.Icc (0 : ℝ) 1 := by
  letI : NeZero a := ⟨ha.ne'⟩
  letI : NeZero b := ⟨hb.ne'⟩
  refine ⟨integral_nonneg (fun x => (sampleOptimum_mem loss K W hbound x).1), ?_⟩
  exact (integral_mono (hint a b ha hb) (integrable_const (1:ℝ))
    (fun x => (sampleOptimum_mem loss K W hbound x).2)).trans_eq (by simp)

theorem sampleMean_le_limit_of_integrable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sampleMean (Fin a) (Fin b) μ loss K W ≤ sampleLimit μ loss K W := by
  unfold sampleLimit
  refine le_ciSup_of_le ?_ (a-1,b-1) ?_
  · refine ⟨1, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact (sampleMean_mem_of_integrable μ loss K W hbound hint
      (Nat.succ_pos p.1) (Nat.succ_pos p.2)).2
  · exact sampleMean_mono_of_integrable μ loss K W hbound hint ha hb
      (show a ≤ a-1+1 by omega) (show b ≤ b-1+1 by omega)

theorem sampleLimit_mem_of_integrable : sampleLimit μ loss K W ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(sampleMean_mem_of_integrable μ loss K W hbound hint
    (Nat.succ_pos 0) (Nat.succ_pos 0)).1.trans
    (sampleMean_le_limit_of_integrable μ loss K W hbound hint (Nat.succ_pos 0) (Nat.succ_pos 0)),
    ciSup_le (fun p => ?_)⟩
  exact (sampleMean_mem_of_integrable μ loss K W hbound hint
    (Nat.succ_pos p.1) (Nat.succ_pos p.2)).2

/-- No monotonicity of the side lengths or control of their ratio is required. -/
theorem sampleMean_tendsto_of_integrable {r c : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => sampleMean (Fin (r n)) (Fin (c n)) μ loss K W)
      atTop (𝓝 (sampleLimit μ loss K W)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    unfold sampleLimit at hx
    obtain ⟨p,hp⟩ := exists_lt_of_lt_ciSup hx
    filter_upwards [hr.eventually (eventually_ge_atTop (p.1+1)),
      hc.eventually (eventually_ge_atTop (p.2+1))] with n hn hn'
    exact hp.trans_le (sampleMean_mono_of_integrable μ loss K W hbound hint
      (Nat.succ_pos p.1) (Nat.succ_pos p.2) hn hn')
  · intro x hx
    filter_upwards [hr.eventually (eventually_gt_atTop 0),
      hc.eventually (eventually_gt_atTop 0)] with n hn hn'
    exact (sampleMean_le_limit_of_integrable μ loss K W hbound hint hn hn').trans_lt hx

end Integrable

section Countable

variable [MeasurableSpace Y] [Countable D] [Fintype K]
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d))

include hW hm

theorem sampleIntegrable (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) :
    SampleIntegrable μ loss K W :=
  sampleIntegrable_of_measurable μ loss K W hb
    (fun _ _ _ _ => sampleOptimum_measurable loss K W hW hm)

theorem sampleMean_mono {a b r c : ℕ} (hbd : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (har : a ≤ r) (hbc : b ≤ c) :
    sampleMean (Fin a) (Fin b) μ loss K W ≤ sampleMean (Fin r) (Fin c) μ loss K W :=
  sampleMean_mono_of_integrable μ loss K W hbd (sampleIntegrable μ loss K W hW hm hbd)
    ha hb har hbc

theorem sampleMean_le_limit {a b : ℕ} (hbd : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    sampleMean (Fin a) (Fin b) μ loss K W ≤ sampleLimit μ loss K W :=
  sampleMean_le_limit_of_integrable μ loss K W hbd (sampleIntegrable μ loss K W hW hm hbd) ha hb

theorem sampleMean_tendsto {r c : ℕ → ℕ} (hbd : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => sampleMean (Fin (r n)) (Fin (c n)) μ loss K W)
      atTop (𝓝 (sampleLimit μ loss K W)) :=
  sampleMean_tendsto_of_integrable μ loss K W hbd (sampleIntegrable μ loss K W hW hm hbd) hr hc

end Countable

end TongWorld.ObserverExtension
end
