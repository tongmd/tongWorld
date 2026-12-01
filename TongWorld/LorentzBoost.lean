import Mathlib

/-! # Explicit Lorentz boosts in every finite spatial dimension
A spatial unit direction splits off a scalar coordinate. The boost acts by
an actual determinant-one two-dimensional map and fixes the perpendicular
kernel, so volume preservation is derived rather than assumed.
-/
namespace TongWorld
open MeasureTheory MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def axialCoordinate (e : E) : E →ₗ[ℝ] ℝ := (innerSL ℝ e).toLinearMap

noncomputable def axialSplit (e : E) (he : ‖e‖ = 1) :
    (ℝ × E) ≃ₗ[ℝ] ((ℝ × ℝ) × LinearMap.ker (axialCoordinate e)) where
  toFun p := ((p.1,axialCoordinate e p.2),⟨p.2-(axialCoordinate e p.2) • e,by
    change @Inner.inner ℝ _ _ e (p.2-(@Inner.inner ℝ _ _ e p.2) • e) = 0
    rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,he]
    ring⟩)
  invFun p := (p.1.1,p.2+(p.1.2) • e)
  left_inv p := by ext <;> simp [axialCoordinate]
  right_inv p := by
    have hp : axialCoordinate e (p.2 : E) = 0 := p.2.property
    have hee : axialCoordinate e e = 1 := by simp [axialCoordinate,real_inner_self_eq_norm_sq,he]
    have hcoord : axialCoordinate e ((p.2 : E)+p.1.2 • e) = p.1.2 := by
      rw [map_add,map_smul,hp,hee]; simp
    ext <;> simp [hcoord]
  map_add' p q := by
    ext <;> simp [map_add,add_smul]; abel
  map_smul' c p := by
    ext <;> simp [map_smul,mul_smul]; module

noncomputable def planeBoost (γ β : ℝ) (h : γ^2-β^2 = 1) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (γ*p.1-β*p.2,γ*p.2-β*p.1)
  invFun p := (γ*p.1+β*p.2,γ*p.2+β*p.1)
  left_inv p := by
    apply Prod.ext
    · dsimp; linear_combination p.1*h
    · dsimp; linear_combination p.2*h
  right_inv p := by
    apply Prod.ext
    · dsimp; linear_combination p.1*h
    · dsimp; linear_combination p.2*h
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring

private theorem planeBoost_det (γ β : ℝ) (h : γ^2-β^2 = 1) :
    LinearMap.det (planeBoost γ β h).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simpa [LinearMap.toMatrix_apply,Basis.coe_finTwoProd_repr,planeBoost,pow_two] using h

noncomputable def lorentzBoost (e : E) (he : ‖e‖ = 1) (γ β : ℝ)
    (h : γ^2-β^2 = 1) : (ℝ × E) ≃ₗ[ℝ] (ℝ × E) :=
  (axialSplit e he).trans (((planeBoost γ β h).prodCongr
    (LinearEquiv.refl ℝ (LinearMap.ker (axialCoordinate e)))).trans (axialSplit e he).symm)

theorem lorentzBoost_apply (e : E) (he : ‖e‖ = 1) (γ β : ℝ) (h : γ^2-β^2 = 1)
    (p : ℝ × E) : lorentzBoost e he γ β h p =
      (γ*p.1-β*(@Inner.inner ℝ _ _ e p.2),
        p.2+((γ-1)*(@Inner.inner ℝ _ _ e p.2)-β*p.1) • e) := by
  apply Prod.ext
  · rfl
  · change p.2-(axialCoordinate e p.2) • e+
      (γ*(axialCoordinate e p.2)-β*p.1) • e = _
    dsimp [axialCoordinate]
    module

theorem lorentzBoost_det [FiniteDimensional ℝ E]
    (e : E) (he : ‖e‖ = 1) (γ β : ℝ) (h : γ^2-β^2 = 1) :
    LinearMap.det (lorentzBoost e he γ β h).toLinearMap = 1 := by
  let S := axialSplit e he
  let B := (planeBoost γ β h).prodCongr
    (LinearEquiv.refl ℝ (LinearMap.ker (axialCoordinate e)))
  have hc : (lorentzBoost e he γ β h).toLinearMap =
      S.symm.toLinearMap.comp (B.toLinearMap.comp S.toLinearMap) := rfl
  rw [hc]
  have hconj := LinearMap.det_conj B.toLinearMap S.symm
  simp only [LinearEquiv.symm_symm,LinearMap.comp_assoc] at hconj
  rw [hconj]
  change LinearMap.det ((planeBoost γ β h).toLinearMap.prodMap
    (LinearMap.id : LinearMap.ker (axialCoordinate e) →ₗ[ℝ] LinearMap.ker (axialCoordinate e))) = (1 : ℝ)
  rw [LinearMap.det_prodMap,planeBoost_det,LinearMap.det_id,mul_one]

theorem lorentzBoost_measurePreserving [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    (e : E) (he : ‖e‖ = 1) (γ β : ℝ) (h : γ^2-β^2 = 1) :
    MeasurePreserving (lorentzBoost e he γ β h) := by
  letI : IsAddHaarMeasure (volume : Measure (ℝ × E)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hd := lorentzBoost_det e he γ β h
  refine ⟨(lorentzBoost e he γ β h).toContinuousLinearEquiv.continuous.measurable,?_⟩
  have hm := map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × E))
    (show LinearMap.det (lorentzBoost e he γ β h).toLinearMap ≠ 0 by rw [hd]; norm_num)
  simpa [hd] using hm

def futureCausal {E : Type*} [NormedAddCommGroup E] (p : ℝ × E) : Prop := ‖p.2‖ ≤ p.1

noncomputable def minkowskiSquare {E : Type*} [NormedAddCommGroup E] (p : ℝ × E) : ℝ :=
  p.1^2-‖p.2‖^2

theorem lorentzBoost_minkowskiSquare (e : E) (he : ‖e‖ = 1) (γ β : ℝ)
    (h : γ^2-β^2 = 1) (p : ℝ × E) :
    minkowskiSquare (lorentzBoost e he γ β h p) = minkowskiSquare p := by
  let a := @Inner.inner ℝ _ _ e p.2
  let b := (γ-1)*a-β*p.1
  have hn : ‖p.2+b • e‖^2 = ‖p.2‖^2+2*b*a+b^2 := by
    rw [norm_add_sq_real,inner_smul_right,norm_smul,he,Real.norm_eq_abs,mul_one,sq_abs]
    rw [real_inner_comm e p.2]
    dsimp [a]
    ring
  rw [lorentzBoost_apply]
  change (γ*p.1-β*a)^2-‖p.2+b • e‖^2 = p.1^2-‖p.2‖^2
  rw [hn]
  dsimp [b]
  linear_combination (p.1^2-a^2)*h

theorem lorentzBoost_futureCausal (e : E) (he : ‖e‖ = 1) (γ β : ℝ)
    (h : γ^2-β^2 = 1) (hγ : 0 < γ) (p : ℝ × E) (hp : futureCausal p) :
    futureCausal (lorentzBoost e he γ β h p) := by
  have hg : |β| < γ := by nlinarith [sq_abs β,abs_nonneg β]
  have ha : |@Inner.inner ℝ _ _ e p.2| ≤ ‖p.2‖ := by
    simpa [he] using abs_real_inner_le_norm e p.2
  have hmul : β*(@Inner.inner ℝ _ _ e p.2) ≤ |β| * p.1 := by
    calc
      _ ≤ |β*(@Inner.inner ℝ _ _ e p.2)| := le_abs_self _
      _ = |β| * |@Inner.inner ℝ _ _ e p.2| := abs_mul _ _
      _ ≤ |β| * ‖p.2‖ := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ ≤ |β| * p.1 := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  have ht : 0 ≤ p.1 := (norm_nonneg _).trans hp
  have htime : 0 ≤ (lorentzBoost e he γ β h p).1 := by
    rw [lorentzBoost_apply]
    dsimp only
    nlinarith [mul_nonneg (sub_nonneg.mpr hg.le) ht]
  have hq := lorentzBoost_minkowskiSquare e he γ β h p
  dsimp [minkowskiSquare] at hq
  have hq0 : 0 ≤ p.1^2-‖p.2‖^2 := by dsimp [futureCausal] at hp; nlinarith [norm_nonneg p.2]
  unfold futureCausal
  nlinarith [norm_nonneg (lorentzBoost e he γ β h p).2]

private theorem lorentzBoost_symm (e : E) (he : ‖e‖ = 1) (γ β : ℝ)
    (h : γ^2-β^2 = 1) :
    (lorentzBoost e he γ β h).symm = lorentzBoost e he γ (-β) (by nlinarith) := by
  apply LinearEquiv.ext
  intro p
  rw [lorentzBoost_apply]
  apply Prod.ext
  · change γ*p.1+β*(axialCoordinate e p.2) = γ*p.1-(-β)*(@Inner.inner ℝ _ _ e p.2)
    dsimp [axialCoordinate]
    ring
  · change p.2-(axialCoordinate e p.2) • e+
      (γ*(axialCoordinate e p.2)+β*p.1) • e = _
    dsimp [axialCoordinate]
    module

theorem lorentzBoost_futureCausal_iff (e : E) (he : ‖e‖ = 1) (γ β : ℝ)
    (h : γ^2-β^2 = 1) (hγ : 0 < γ) (p : ℝ × E) :
    futureCausal (lorentzBoost e he γ β h p) ↔ futureCausal p := by
  constructor
  · intro hp
    have hh := lorentzBoost_futureCausal e he γ (-β) (by nlinarith) hγ
      (lorentzBoost e he γ β h p) hp
    rw [← lorentzBoost_symm e he γ β h] at hh
    simpa using hh
  · exact lorentzBoost_futureCausal e he γ β h hγ p

/-- Every future timelike displacement is carried to its actual rest-frame
proper time by an explicitly constructed, volume-preserving cone automorphism. -/
theorem exists_rest_lorentz_boost [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    (p : ℝ × E) (hp : ‖p.2‖ < p.1) :
    ∃ F : (ℝ × E) ≃ₗ[ℝ] (ℝ × E), MeasurePreserving F ∧
      (∀ q, futureCausal (F q) ↔ futureCausal q) ∧
      F p = (Real.sqrt (minkowskiSquare p),0) := by
  by_cases hz : p.2 = 0
  · refine ⟨LinearEquiv.refl ℝ _,MeasurePreserving.id _,fun _ => Iff.rfl,?_⟩
    have ht : 0 ≤ p.1 := by simpa [hz] using hp.le
    apply Prod.ext
    · simp [minkowskiSquare,hz,Real.sqrt_sq ht]
    · exact hz
  · let R := ‖p.2‖
    have hR : 0 < R := norm_pos_iff.mpr hz
    let e := R⁻¹ • p.2
    have he : ‖e‖ = 1 := by
      dsimp [e]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      exact inv_mul_cancel₀ hR.ne'
    let s := Real.sqrt (minkowskiSquare p)
    have hs : 0 < s := by
      apply Real.sqrt_pos.mpr
      dsimp [minkowskiSquare]
      nlinarith [norm_nonneg p.2]
    have hs2 : s^2 = p.1^2-R^2 := Real.sq_sqrt (by
      dsimp [minkowskiSquare] at hs ⊢
      nlinarith [norm_nonneg p.2])
    have hγ : 0 < p.1/s := div_pos (hR.trans hp) hs
    have hhyper : (p.1/s)^2-(R/s)^2 = 1 := by
      field_simp
      nlinarith
    let F := lorentzBoost e he (p.1/s) (R/s) hhyper
    refine ⟨F,lorentzBoost_measurePreserving e he _ _ hhyper,
      fun q => lorentzBoost_futureCausal_iff e he _ _ hhyper hγ q,?_⟩
    have hei : @Inner.inner ℝ _ _ e p.2 = R := by
      dsimp [e]
      rw [inner_smul_left,real_inner_self_eq_norm_sq]
      change R⁻¹*R^2 = R
      field_simp
      ring
    rw [show F p = _ from lorentzBoost_apply e he _ _ hhyper p,hei]
    apply Prod.ext
    · change (p.1/s)*p.1-(R/s)*R = s
      field_simp
      nlinarith
    · have hc : (p.1/s-1)*R-(R/s)*p.1 = -R := by ring
      rw [hc]
      dsimp [e]
      rw [smul_smul]
      simp [hR.ne']

end TongWorld
