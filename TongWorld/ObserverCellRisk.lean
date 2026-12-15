import TongWorld.ObserverCellMean
import TongWorld.ObserverProjection
import TongWorld.ObserverSample

/-! # Risk for a fixed code with independent cell noise

After fixing the row and column inputs, each cell reads a separate coordinate.
The mean risk of a fixed code is the risk computed with the cell means.
Changing one noise coordinate changes this risk by at most the reciprocal
of the number of cells.
-/

noncomputable section
open MeasureTheory
namespace TongWorld.ObserverExtension

variable {I J Ω Y D K : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]

theorem iid_coordinate (μ : Measure Ω) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (fun x : I → Ω => x i) (Measure.pi (fun _ : I => μ)) μ := by
  let a : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  exact (measurePreserving_funUnique μ Unit).comp (iid_projection μ a)

theorem iid_coordinate_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (i : I) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ x : I → Ω, f (x i) ∂Measure.pi (fun _ : I => μ)) = ∫ z, f z ∂μ := by
  have hp := iid_coordinate μ i
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (congrArg (fun ν => ∫ z, f z ∂ν) hp.map_eq)

theorem risk_cell_change (loss : Y → D → ℝ) (X X' : I → J → Y)
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) (q : Code I J K D)
    (a : I × J) (hfix : ∀ i j, (i,j) ≠ a → X i j = X' i j) :
    |risk loss X q - risk loss X' q| ≤ 1 / ((Fintype.card I : ℝ) * Fintype.card J) := by
  unfold risk avg
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    (Nat.cast_nonneg (Fintype.card J))
  rw [← sub_div, abs_div, abs_of_nonneg hn]
  refine div_le_div_of_nonneg_right ?_ hn
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_sub_distrib,
    Finset.sum_eq_single a]
  · have h := hb (X a.1 a.2) (q.table a.1 (q.label a.2))
    have h' := hb (X' a.1 a.2) (q.table a.1 (q.label a.2))
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨i,j⟩ _ h
    simp only [hfix i j h, sub_self]
  · simp

variable [Nonempty I] [Nonempty J]

theorem risk_mem (loss : Y → D → ℝ) (X : I → J → Y)
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) (q : Code I J K D) :
    risk loss X q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(avg_const (I := I) (J := J) 0).ge.trans
     (avg_mono fun i j => (hb (X i j) (q.table i (q.label j))).1),
   (avg_mono fun i j => (hb (X i j) (q.table i (q.label j))).2).trans_eq (avg_const 1)⟩

variable [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (u : I → Ω) (v : J → Ω) (q : Code I J K D)

include hW hm

theorem cellLoss_measurable (x y : Ω) (d : D) : Measurable (fun z => loss (W x y z) d) :=
  (hm d).comp (hW.comp (by fun_prop : Measurable (fun z => (x, y, z))))

omit [Nonempty I] [Nonempty J] in
theorem cellRisk_measurable :
    Measurable (fun e : I × J → Ω => risk loss (fun i j => W (u i) (v j) (e (i,j))) q) := by
  unfold risk avg
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_) _
  exact (cellLoss_measurable loss W hW hm _ _ _).comp (measurable_pi_apply (i,j))

include hb

theorem cellRisk_integrable :
    Integrable (fun e : I × J → Ω => risk loss (fun i j => W (u i) (v j) (e (i,j))) q)
      (Measure.pi (fun _ : I × J => μ)) := by
  refine (integrable_const (1 : ℝ)).mono'
    (cellRisk_measurable loss W hW hm u v q).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro e
  obtain ⟨h₀, h₁⟩ := risk_mem loss (fun i j => W (u i) (v j) (e (i,j))) hb q
  rwa [Real.norm_eq_abs, abs_of_nonneg h₀]

omit [Nonempty I] [Nonempty J] in
theorem cellRisk_integral :
    (∫ e : I × J → Ω, risk loss (fun i j => W (u i) (v j) (e (i,j))) q
      ∂Measure.pi (fun _ : I × J => μ)) =
    risk (fun L d => L d) (fun i j => cellMean μ loss W (u i) (v j)) q := by
  let f (i : I) (j : J) (z : Ω) := loss (W (u i) (v j) z) (q.table i (q.label j))
  have hf (i : I) (j : J) : Measurable (f i j) := cellLoss_measurable loss W hW hm _ _ _
  have hi (i : I) (j : J) : Integrable (fun e : I × J → Ω => f i j (e (i,j)))
      (Measure.pi (fun _ : I × J => μ)) := by
    refine (integrable_const (1 : ℝ)).mono'
      ((hf i j).comp (measurable_pi_apply (i,j))).aestronglyMeasurable
      (Filter.Eventually.of_forall ?_)
    intro e
    obtain ⟨h₀,h₁⟩ := hb (W (u i) (v j) (e (i,j))) (q.table i (q.label j))
    simpa only [Real.norm_eq_abs, f, abs_of_nonneg h₀] using h₁
  unfold risk avg
  rw [integral_div, integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => iid_coordinate_integral μ (i,j) (hf i j)

/-- A one-sided deviation for a single code, conditional on the row and column inputs. -/
theorem cellRisk_lower {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun _ : I × J => μ)).real {e |
      t ≤ risk (fun L d => L d) (fun i j => cellMean μ loss W (u i) (v j)) q -
        risk loss (fun i j => W (u i) (v j) (e (i,j))) q} ≤
    Real.exp (-2 * (Fintype.card I : ℝ) * Fintype.card J * t^2) := by
  rw [← cellRisk_integral μ loss W hW hm hb u v q]
  refine (bounded_differences_lower (fun _ : I × J => μ) _
    (fun _ => 1 / ((Fintype.card I : ℝ) * Fintype.card J))
    (cellRisk_measurable loss W hW hm u v q) ⟨1, ?_⟩ ?_ ht).trans_eq ?_
  · intro e
    obtain ⟨h₀,h₁⟩ := risk_mem loss (fun i j => W (u i) (v j) (e (i,j))) hb q
    rwa [abs_of_nonneg h₀]
  · intro a e e' h
    exact risk_cell_change loss _ _ hb q a (fun i j hij => congrArg (W (u i) (v j)) (h _ hij))
  · have hi : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hj : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    field_simp
    ring

end TongWorld.ObserverExtension
end
