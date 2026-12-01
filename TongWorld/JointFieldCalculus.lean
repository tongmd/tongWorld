import TongWorld.CoordinateBridge

/-! # Joint parameter/space derivatives for variational field families -/
namespace TongWorld

noncomputable def parameterD {n : ℕ} (F : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (x : Fin n → ℝ) : ℝ := deriv (fun ε => F ε x) t

theorem partialD_slice_eq_joint {n : ℕ} (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : Differentiable ℝ (Function.uncurry F)) (t : ℝ) (k : Fin n) (x : Fin n → ℝ) :
    partialD (F t) k x = fderiv ℝ (Function.uncurry F) (t,x) (0,Pi.single k 1) := by
  have hd := ((hF (t,x)).hasFDerivAt).comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  simpa only [partialD, Function.comp_def, Function.uncurry_apply_pair,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply] using
    congrArg (fun L => L (Pi.single k 1)) hd.fderiv

theorem parameterD_eq_joint {n : ℕ} (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : Differentiable ℝ (Function.uncurry F)) (t : ℝ) (x : Fin n → ℝ) :
    parameterD F t x = fderiv ℝ (Function.uncurry F) (t,x) (1,0) := by
  have hd := ((hF (t,x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact hd.deriv

theorem joint_partialD_contDiff {n r : ℕ} (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (r+1) (Function.uncurry F)) (k : Fin n) :
    ContDiff ℝ r (fun p : ℝ × (Fin n → ℝ) => partialD (F p.1) k p.2) := by
  have hdiff : Differentiable ℝ (Function.uncurry F) := hF.differentiable (by norm_cast; omega)
  have he : (fun p : ℝ × (Fin n → ℝ) => partialD (F p.1) k p.2) =
      fun p => fderiv ℝ (Function.uncurry F) p (0,Pi.single k 1) := by
    funext p
    exact partialD_slice_eq_joint F hdiff p.1 k p.2
  rw [he]
  exact (hF.fderiv_right (m := r) (by norm_cast)).clm_apply contDiff_const

theorem joint_parameterD_contDiff {n r : ℕ} (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (r+1) (Function.uncurry F)) :
    ContDiff ℝ r (Function.uncurry (parameterD F)) := by
  have hdiff : Differentiable ℝ (Function.uncurry F) := hF.differentiable (by norm_cast; omega)
  have he : Function.uncurry (parameterD F) =
      fun p : ℝ × (Fin n → ℝ) => fderiv ℝ (Function.uncurry F) p (1,0) := by
    funext p
    exact parameterD_eq_joint F hdiff p.1 p.2
  rw [he]
  exact (hF.fderiv_right (m := r) (by norm_cast)).clm_apply contDiff_const

private theorem fderiv_directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (hF : ContDiff ℝ 2 F) (u v x : E) :
    fderiv ℝ (fun y => fderiv ℝ F y v) x u = fderiv ℝ (fderiv ℝ F) x u v := by
  have hd : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const v)]
  simp

/-- Actual parameter/space mixed derivatives commute under joint C²
regularity. This is the analytic bridge needed by nonlinear metric families. -/
theorem parameterD_partialD_commute {n : ℕ} (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (t : ℝ) (k : Fin n) (x : Fin n → ℝ) :
    parameterD (fun ε y => partialD (F ε) k y) t x = partialD (parameterD F t) k x := by
  have hd : Differentiable ℝ (Function.uncurry F) := hF.differentiable (by norm_num)
  have hs := joint_partialD_contDiff (r := 1) F hF k
  have ht := joint_parameterD_contDiff (r := 1) F hF
  rw [parameterD_eq_joint _ (hs.differentiable (by norm_num)),
    partialD_slice_eq_joint _ (ht.differentiable (by norm_num))]
  have he₁ : Function.uncurry (fun ε y => partialD (F ε) k y) =
      fun p : ℝ × (Fin n → ℝ) => fderiv ℝ (Function.uncurry F) p (0,Pi.single k 1) := by
    funext p
    exact partialD_slice_eq_joint F hd p.1 k p.2
  have he₂ : Function.uncurry (parameterD F) =
      fun p : ℝ × (Fin n → ℝ) => fderiv ℝ (Function.uncurry F) p (1,0) := by
    funext p
    exact parameterD_eq_joint F hd p.1 p.2
  rw [he₁,he₂,fderiv_directional _ hF,fderiv_directional _ hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem parameterD_hasDerivAt {n : ℕ} (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : Differentiable ℝ (Function.uncurry F)) (t : ℝ) (x : Fin n → ℝ) :
    HasDerivAt (fun ε => F ε x) (parameterD F t x) t := by
  have hd : DifferentiableAt ℝ (fun ε => F ε x) t := by
    convert (hF (t,x)).comp t
      ((differentiableAt_id (𝕜 := ℝ) (x := t)).prodMk (differentiableAt_const x)) using 1
  exact hd.hasDerivAt

theorem parameterD_partialD_hasDerivAt {n : ℕ} (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (t : ℝ) (k : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun ε => partialD (F ε) k x) (partialD (parameterD F t) k x) t := by
  have hd := parameterD_hasDerivAt (fun ε y => partialD (F ε) k y)
    ((joint_partialD_contDiff (r := 1) F hF k).differentiable (by norm_num)) t x
  rw [parameterD_partialD_commute F hF] at hd
  exact hd

end TongWorld
