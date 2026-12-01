import TongWorld.FieldStationarity

/-! # The Klein–Gordon equation from a continuous-domain action -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators ContDiff

noncomputable def kleinGordonAction {n : ℕ} (a b : Fin n → ℝ) (σ : Fin n → ℝ)
    (m : ℝ) (φ : (Fin n → ℝ) → ℝ) : ℝ :=
  (1/2 : ℝ) * ((∑ i, σ i * ∫ x in Set.Icc a b, partialD φ i x ^ 2) -
    m^2 * ∫ x in Set.Icc a b, φ x ^ 2)

theorem kleinGordonAction_first_variation {n : ℕ} (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (σ : Fin (n+1) → ℝ) (m : ℝ) (φ η : (Fin (n+1) → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 1 η)
    (hb : ∀ i x, x i = a i ∨ x i = b i → η x = 0) :
    HasDerivAt (fun ε => kleinGordonAction a b σ m (fun x => φ x + ε * η x))
      (-(∫ x in Set.Icc a b, η x * (flatWaveOperator σ φ x + m^2 * φ x))) 0 := by
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hi (i : Fin (n+1)) : ContDiff ℝ 1 (partialD φ i) := contDiff_partialD φ hφ i
  have hff (i : Fin (n+1)) : IntegrableOn (fun x => partialD φ i x ^ 2) (Set.Icc a b) :=
    ((hi i).continuous.pow 2).integrableOn_Icc
  have hfg (i : Fin (n+1)) : IntegrableOn (fun x => partialD φ i x * partialD η i x) (Set.Icc a b) :=
    ((hi i).continuous.mul (continuous_partialD η hη i)).integrableOn_Icc
  have hgg (i : Fin (n+1)) : IntegrableOn (fun x => partialD η i x ^ 2) (Set.Icc a b) :=
    ((continuous_partialD η hη i).pow 2).integrableOn_Icc
  have hd := ((quadraticFieldAction_hasDerivAt (volume.restrict (Set.Icc a b)) σ
    (fun i => partialD φ i) (fun i => partialD η i) hff hfg hgg).sub
    ((integral_square_affine_hasDerivAt (volume.restrict (Set.Icc a b)) φ η
      (hφ.continuous.pow 2).integrableOn_Icc (hφ.continuous.mul hη.continuous).integrableOn_Icc
      (hη.continuous.pow 2).integrableOn_Icc).const_mul (m^2))).const_mul (1/2 : ℝ)
  have he : (fun ε => kleinGordonAction a b σ m (fun x => φ x + ε*η x)) =
      fun ε => (1/2 : ℝ) * (quadraticFieldAction (volume.restrict (Set.Icc a b)) σ
        (fun i x => partialD φ i x + ε*partialD η i x) -
        m^2 * (∫ x in Set.Icc a b, (φ x + ε*η x)^2)) := by
    funext ε
    unfold kleinGordonAction quadraticFieldAction
    simp_rw [partialD_add_const_mul φ η (hφ.differentiable (by norm_num))
      (hη.differentiable (by norm_num))]
  rw [he]
  have hip (i : Fin (n+1)) := box_integration_by_parts a b hab (partialD φ i) η
    (hi i) hη i (hb i)
  have hil (i : Fin (n+1)) : IntegrableOn (fun x => η x * partialD (partialD φ i) i x) (Set.Icc a b) :=
    (hη.continuous.mul (continuous_partialD _ (hi i) i)).integrableOn_Icc
  have hmass : IntegrableOn (fun x => η x * φ x) (Set.Icc a b) :=
    (hη.continuous.mul hφ.continuous).integrableOn_Icc
  have hwave : (∫ x in Set.Icc a b, η x * flatWaveOperator σ φ x) =
      ∑ i, σ i * ∫ x in Set.Icc a b, η x * partialD (partialD φ i) i x := by
    have hp (x : Fin (n+1) → ℝ) : η x * flatWaveOperator σ φ x =
        ∑ i, σ i * (η x * partialD (partialD φ i) i x) := by
      unfold flatWaveOperator
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [hp]
    rw [integral_finset_sum _ (fun i _ => (hil i).const_mul (σ i))]
    simp_rw [integral_const_mul]
  have hiwave : IntegrableOn (fun x => η x * flatWaveOperator σ φ x) (Set.Icc a b) :=
    (hη.continuous.mul (continuous_finset_sum _ (fun i _ => continuous_const.mul
      (continuous_partialD _ (hi i) i)))).integrableOn_Icc
  convert hd using 1
  simp_rw [hip]
  have hexpand : (fun x => η x * (flatWaveOperator σ φ x + m^2 * φ x)) =
      fun x => η x * flatWaveOperator σ φ x + m^2 * (η x * φ x) := by funext x; ring
  rw [hexpand, integral_add hiwave (hmass.const_mul (m^2)), hwave, integral_const_mul]
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hcomm : (∫ x in Set.Icc a b, φ x * η x) = ∫ x in Set.Icc a b, η x * φ x := by
    simp_rw [mul_comm (φ _) (η _)]
  rw [hcomm]
  ring

/-- Stationarity of the actual scalar action implies the Klein–Gordon PDE
at every interior point, by the smooth-test fundamental lemma. -/
theorem kleinGordon_of_stationary {n : ℕ} (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (σ : Fin (n+1) → ℝ) (m : ℝ) (φ : (Fin (n+1) → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 φ)
    (hstat : ∀ η : (Fin (n+1) → ℝ) → ℝ, ContDiff ℝ 1 η →
      (∀ i x, x i = a i ∨ x i = b i → η x = 0) →
      HasDerivAt (fun ε => kleinGordonAction a b σ m (fun x => φ x + ε*η x)) 0 0) :
    ∀ x ∈ openBox a b, flatWaveOperator σ φ x + m^2 * φ x = 0 := by
  have hc : Continuous (fun x => flatWaveOperator σ φ x + m^2 * φ x) := by
    exact (continuous_finset_sum _ (fun i _ => continuous_const.mul
      (continuous_partialD _ (contDiff_partialD φ hφ i) i))).add
      (continuous_const.mul hφ.continuous)
  apply box_fundamental_lemma a b _ hc
  intro g hg hs ht
  have hg₁ : ContDiff ℝ 1 g := contDiff_infty.mp hg 1
  have hb : ∀ i x, x i = a i ∨ x i = b i → g x = 0 := by
    intro i x hx
    apply image_eq_zero_of_nmem_tsupport
    intro hxg
    have hi := ht hxg i (Set.mem_univ i)
    rcases hx with hx | hx
    · exact (ne_of_gt hi.1) hx
    · exact (ne_of_lt hi.2) hx
  have he := (kleinGordonAction_first_variation a b hab σ m φ g hφ hg₁ hb).unique (hstat g hg₁ hb)
  exact neg_eq_zero.mp he

end TongWorld
