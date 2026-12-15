import TongWorld.ObserverPopulation
import TongWorld.ObserverSampleCompact
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Transfer from finite to compact readouts

A common modulus of continuity for the loss gives finite readout grids.
Rounding on a finite sample requires no measurable selection. At population
level the argument only composes an existing grid code with the grid map.
-/

open MeasureTheory
noncomputable section
namespace TongWorld.ObserverExtension

variable {Ω Y D : Type*}

/-- Total boundedness gives one finite menu that works for every observation. -/
theorem loss_readout_grid [MetricSpace D] [CompactSpace D] [Nonempty D]
    (loss : Y → D → ℝ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y d d', dist d d' < δ → |loss y d - loss y d'| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ (point : Fin n → D) (round : D → Fin n),
      ∀ y d, loss y (point (round d)) ≤ loss y d + ε := by
  obtain ⟨δ,hδ,hmod⟩ := hu ε hε
  obtain ⟨s,_,hs,hcover⟩ := isCompact_univ.finite_cover_balls (X := D) hδ
  letI : Fintype s := hs.fintype
  have hnear (d : D) : ∃ z : s, dist (z : D) d < δ := by
    obtain ⟨z,hz,hd⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ d))
    exact ⟨⟨z,hz⟩, (dist_comm z d).trans_lt (Metric.mem_ball.mp hd)⟩
  choose near hn using hnear
  letI : Nonempty s := Nonempty.map near ‹Nonempty D›
  let e := Fintype.equivFin s
  refine ⟨_,Fintype.card_pos,fun i => (e.symm i).val,fun d => e (near d),?_⟩
  intro y d
  simp only [Equiv.symm_apply_apply]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (hmod y _ _ (hn d)).le)

theorem grid_loss_measurable [MeasurableSpace Y] [MeasurableSpace D]
    (loss : Y → D → ℝ) (hm : Measurable (fun p : Y × D => loss p.1 p.2))
    {n : ℕ} (point : Fin n → D) :
    Measurable (fun p : Y × Fin n => loss p.1 (point p.2)) :=
  hm.comp (measurable_fst.prodMk ((measurable_of_finite point).comp measurable_snd))

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (K : Type*) [Nonempty K] (W : Ω → Ω → Ω → Y)

/-- A population code on the grid is a measurable population code on D. -/
theorem population_le_grid [MeasurableSpace D] [MeasurableSpace K]
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) {n : ℕ} (hn : 0 < n) (point : Fin n → D) :
    population μ (cellMean μ loss W) K ≤
      population μ (cellMean μ (fun y i => loss y (point i)) W) K := by
  letI : NeZero n := ⟨hn.ne'⟩
  apply le_population
  intro s g hs hg
  exact population_test μ (cellMean μ loss W)
    (fun u v d => (cellMean_mem μ loss W hb u v d).1) s
    (fun u k => point (g u k)) hs (fun k => (measurable_of_finite point).comp (hg k))

/-- The cost of rounding the sample infimum persists after taking the
supremum over all nonempty rectangles. -/
theorem sampleLimit_grid_le [Nonempty D] (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hI : SampleIntegrable μ loss K W) {n : ℕ} (hn : 0 < n) (point : Fin n → D)
    (round : D → Fin n) {ε : ℝ} (he : ∀ y d, loss y (point (round d)) ≤ loss y d + ε)
    (hG : SampleIntegrable μ (fun y i => loss y (point i)) K W) :
    sampleLimit μ (fun y i => loss y (point i)) K W ≤ sampleLimit μ loss K W + ε := by
  letI : NeZero n := ⟨hn.ne'⟩
  refine ciSup_le fun p => ?_
  have ha := Nat.succ_pos p.1
  have hb' := Nat.succ_pos p.2
  have hsmall := hG _ _ ha hb'
  have hbig := hI _ _ ha hb'
  have hu := sampleMean_le_limit_of_integrable μ loss K W hb hI ha hb'
  refine le_trans ?_ (add_le_add_right hu ε)
  unfold sampleMean
  have hε : (∫ _ : SampleIndex (Fin (p.1+1)) (Fin (p.2+1)) → Ω, ε
      ∂Measure.pi (fun _ => μ)) = ε := by simp
  rw [← hε, ← integral_add hbig (integrable_const ε)]
  exact integral_mono hsmall (hbig.add (integrable_const _)) (fun x =>
    (grid_cost loss (sampleArray W x) K point round (fun y d => (hb y d).1) he).2)

variable [MeasurableSpace Y] [MeasurableSpace D] [MetricSpace D] [CompactSpace D]
    [Nonempty D] [Fintype K] [MeasurableSpace K]
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : Measurable (fun p : Y × D => loss p.1 p.2))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y d d', dist d d' < δ → |loss y d - loss y d'| < ε)

include hW hm hb hu

omit [MeasurableSpace K] in
theorem sampleIntegrable_of_readout_modulus : SampleIntegrable μ loss K W := by
  have hc (y : Y) : Continuous (loss y) := by
    refine Metric.continuous_iff.mpr fun b ε hε => ?_
    obtain ⟨δ,hδ,hmod⟩ := hu ε hε
    exact ⟨δ,hδ,fun a ha => by simpa only [Real.dist_eq] using hmod y a b ha⟩
  have hm' (d : D) : Measurable (fun y => loss y d) :=
    hm.comp (measurable_id.prodMk measurable_const)
  exact sampleIntegrable_of_measurable μ loss K W hb fun _ _ _ _ =>
    sampleOptimum_measurable_of_continuous loss K W hW hm' hc hb

variable (hgrid : ∀ n : ℕ, 0 < n → ∀ point : Fin n → D,
    population μ (cellMean μ (fun y i => loss y (point i)) W) K ≤
      sampleLimit μ (fun y i => loss y (point i)) K W)

include hgrid

/-- The finite readout inequalities imply the compact readout inequality.
The rounding map acts only on finite code tables. -/
theorem population_le_sampleLimit_of_grids :
    population μ (cellMean μ loss W) K ≤ sampleLimit μ loss K W := by
  have hi := sampleIntegrable_of_readout_modulus μ loss K W hW hm hb hu
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn,point,round,he⟩ := loss_readout_grid loss hu hε
  letI : NeZero n := ⟨hn.ne'⟩
  have hg : SampleIntegrable μ (fun y i => loss y (point i)) K W :=
    sampleIntegrable μ _ K W hW (fun i =>
      hm.comp (measurable_id.prodMk (measurable_const (a := point i))))
      (fun y i => hb y (point i))
  exact (population_le_grid μ loss K W hb hn point).trans
    ((hgrid n hn point).trans (sampleLimit_grid_le μ loss K W hb hi hn point round he hg))

/-- For a finite measurable state alphabet, the reverse inequality follows
by testing the measurable population codes on each sample. -/
theorem sampleLimit_eq_population_of_grids [MeasurableSingletonClass K] :
    sampleLimit μ loss K W = population μ (cellMean μ loss W) K :=
  le_antisymm (sampleLimit_le_population μ loss W hW hm hb
    (sampleIntegrable_of_readout_modulus μ loss K W hW hm hb hu))
    (population_le_sampleLimit_of_grids μ loss K W hW hm hb hu hgrid)

end TongWorld.ObserverExtension
end
