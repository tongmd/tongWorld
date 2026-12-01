import TongWorld.MaxwellEquations
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # From stationary field actions to pointwise Euler–Lagrange equations

The fundamental lemma is applied to genuine smooth compactly supported test
functions on an open box, and continuity upgrades almost-everywhere equations
to pointwise equations. -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators ContDiff

noncomputable def openBox {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ioo (a i) (b i))

theorem openBox_isOpen {n : ℕ} (a b : Fin n → ℝ) : IsOpen (openBox a b) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

theorem openBox_subset_Icc {n : ℕ} (a b : Fin n → ℝ) : openBox a b ⊆ Set.Icc a b := by
  intro x hx
  exact ⟨fun i => (hx i (Set.mem_univ i)).1.le, fun i => (hx i (Set.mem_univ i)).2.le⟩

theorem box_fundamental_lemma {n : ℕ} (a b : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f)
    (h : ∀ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ openBox a b → (∫ x in Set.Icc a b, g x * f x) = 0) :
    ∀ x ∈ openBox a b, f x = 0 := by
  have ha := (openBox_isOpen a b).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (f := f) (μ := volume) (hf.continuousOn.locallyIntegrableOn (openBox_isOpen a b).measurableSet) (fun g hg hs ht => by
      have hz : ∀ x ∉ Set.Icc a b, g x * f x = 0 := by
        intro x hx
        have hn : x ∉ tsupport g := fun hxg => hx (openBox_subset_Icc a b (ht hxg))
        rw [image_eq_zero_of_nmem_tsupport hn, zero_mul]
      change (∫ x, g x * f x) = 0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      exact h g hg hs ht)
  have hae : f =ᵐ[volume.restrict (openBox a b)] 0 := by
    exact (ae_restrict_iff' (openBox_isOpen a b).measurableSet).mpr ha
  exact volume.eqOn_open_of_ae_eq hae (openBox_isOpen a b) hf.continuousOn continuous_const.continuousOn

/-- The first variation vanishes for all admissible potentials only if the
Maxwell equation holds pointwise on the interior. All signature weights are
nonzero, as for a nondegenerate diagonal metric. -/
theorem maxwell_of_stationary {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : a ≤ b)
    (σ : Fin (n + 1) → ℝ) (hσ : ∀ i, σ i ≠ 0)
    (A : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (hA : ∀ i, ContDiff ℝ 2 (A i))
    (hstat : ∀ η : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ,
      (∀ i, ContDiff ℝ 2 (η i)) →
      (∀ j i x, x i = a i ∨ x i = b i → η j x = 0) →
      HasDerivAt (fun ε => maxwellAction a b σ (fun i x => A i x + ε * η i x)) 0 0) :
    ∀ j x, x ∈ openBox a b → maxwellResidual σ A j x = 0 := by
  intro j
  have hc : Continuous (maxwellResidual σ A j) :=
    continuous_finset_sum _ (fun i _ => continuous_const.mul
      (continuous_partialD _ (fieldStrength_contDiff A hA i j) i))
  apply box_fundamental_lemma a b _ hc
  intro g hg hs ht
  let η : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun k => if k = j then g else fun _ => 0
  have hη : ∀ k, ContDiff ℝ 2 (η k) := by
    intro k
    by_cases hk : k = j
    · simpa [η, hk] using (contDiff_infty.mp hg 2)
    · simp only [η, hk, if_false]
      exact contDiff_const
  have hb : ∀ k i x, x i = a i ∨ x i = b i → η k x = 0 := by
    intro k i x hx
    by_cases hk : k = j
    · simp only [η, hk, if_true]
      apply image_eq_zero_of_nmem_tsupport
      intro hxg
      have hi := ht hxg i (Set.mem_univ i)
      rcases hx with hx | hx
      · exact (ne_of_gt hi.1) hx
      · exact (ne_of_lt hi.2) hx
    · simp [η, hk]
  have hv := (maxwellAction_first_variation a b hab σ A η hA hη hb).unique (hstat η hη hb)
  rw [Fintype.sum_prod_type] at hv
  have hp (i k : Fin (n + 1)) :
      (∫ x in Set.Icc a b, η k x * partialD (fieldStrength A i k) i x) =
        if k = j then (∫ x in Set.Icc a b, g x * partialD (fieldStrength A i k) i x) else 0 := by
    by_cases hk : k = j <;> simp [η, hk]
  simp_rw [hp] at hv
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hv
  have hi (i : Fin (n + 1)) :
      IntegrableOn (fun x => g x * partialD (fieldStrength A i j) i x) (Set.Icc a b) :=
    (hg.continuous.mul (continuous_partialD _ (fieldStrength_contDiff A hA i j) i)).integrableOn_Icc
  have he : σ j * (∫ x in Set.Icc a b, g x * maxwellResidual σ A j x) = 0 := by
    have hprod (x : Fin (n + 1) → ℝ) : g x * maxwellResidual σ A j x =
        ∑ i, σ i * (g x * partialD (fieldStrength A i j) i x) := by
      unfold maxwellResidual
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [hprod]
    rw [integral_finset_sum _ (fun i _ => (hi i).const_mul (σ i))]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    convert hv using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact (mul_eq_zero.mp he).resolve_left (hσ j)

end TongWorld
