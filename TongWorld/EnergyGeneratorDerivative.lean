import TongWorld.UnboundedMultiplication

/-! # Strong Schrödinger differentiation on the maximal energy domain -/
namespace TongWorld
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (h : X → ℝ) (hh : Measurable h)

theorem energyPhase_hasDerivAt (t : ℝ) (x : X) :
    HasDerivAt (fun s : ℝ => energyPhase h s x)
      (-Complex.I * (h x : ℂ) * energyPhase h t x) t := by
  have hd := (((hasDerivAt_id t).mul_const (h x)).ofReal_comp.const_mul
    (-Complex.I)).cexp
  simpa [energyPhase, mul_comm, mul_left_comm, mul_assoc] using hd

theorem energyPhase_sub_one_bound (t : ℝ) (x : X) :
    ‖energyPhase h t x - 1‖ ≤ |h x| * |t| := by
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => energyPhase h s x)
    (f' := fun s => -Complex.I*(h x : ℂ)*energyPhase h s x)
    (s := Set.univ) (C := |h x|)
    (fun s _ => (energyPhase_hasDerivAt h s x).hasDerivWithinAt)
    (fun s _ => by simp [norm_mul, energyPhase_norm, Complex.norm_real, Real.norm_eq_abs])
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ 0) (Set.mem_univ t)
  simpa [energyPhase, Real.norm_eq_abs] using hb

theorem energy_slope_bound (f : Lp ℂ 2 μ) (t : ℝ) (x : X) :
    ‖t⁻¹ • ((energyPhase h t x - 1)*f x)‖ ≤ ‖(h x : ℂ)*f x‖ := by
  by_cases ht : t = 0
  · simp only [ht,inv_zero,zero_smul,norm_zero]
    exact norm_nonneg _
  have hn : |t| ≠ 0 := abs_ne_zero.mpr ht
  rw [norm_smul, norm_inv, Real.norm_eq_abs, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    |t|⁻¹ * (‖energyPhase h t x-1‖ * ‖f x‖) ≤
        |t|⁻¹ * ((|h x| * |t|)*‖f x‖) := by
      gcongr
      exact energyPhase_sub_one_bound h t x
    _ = |h x| * ‖f x‖ := by field_simp; ring

/-- The strong derivative is proved in the L² norm on exactly the maximal
multiplication domain, using the square-integrable dominating function 4|hf|². -/
theorem energyAction_hasDerivAt_zero (f : (energyOperator μ h).domain) :
    HasDerivAt (fun t : ℝ => energyAction μ h hh t f.val)
      (-Complex.I • energyOperator μ h f) 0 := by
  let q : ℝ → X → ℂ := fun t x =>
    t⁻¹ • ((energyPhase h t x-1)*f.val x) - (-Complex.I)*((h x : ℂ)*f.val x)
  let F : ℝ → X → ℝ := fun t x => ‖q t x‖^2
  have hm (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    have he := ((energyPhase_measurable h hh t).aestronglyMeasurable.sub (aestronglyMeasurable_const (b := (1 : ℂ)))).mul
      (Lp.aestronglyMeasurable f.val)
    exact ((he.const_smul (t⁻¹)).sub
      (f.property.aestronglyMeasurable.const_mul (-Complex.I))).norm.pow 2
  have hi : Integrable (fun x => 4*‖(h x : ℂ)*f.val x‖^2) μ := by
    apply Integrable.const_mul
    exact (memLp_two_iff_integrable_sq f.property.aestronglyMeasurable.norm).mp
      f.property.norm
  have hb (t : ℝ) (x : X) : ‖F t x‖ ≤ 4*‖(h x : ℂ)*f.val x‖^2 := by
    have ht := energy_slope_bound μ h f.val t x
    have hs : ‖q t x‖ ≤ ‖t⁻¹ • ((energyPhase h t x-1)*f.val x)‖ +
        ‖(-Complex.I)*((h x : ℂ)*f.val x)‖ := norm_sub_le _ _
    rw [norm_mul (-Complex.I), norm_neg, Complex.norm_I, one_mul] at hs
    change |‖q t x‖^2| ≤ 4*‖(h x : ℂ)*f.val x‖^2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (q t x),norm_nonneg ((h x : ℂ)*f.val x)]
  have ht (x : X) : Tendsto (fun t => F t x) (𝓝[≠] 0) (𝓝 0) := by
    have hd := ((energyPhase_hasDerivAt h 0 x).mul_const (f.val x)).tendsto_slope_zero
    have hd' : Tendsto (fun t : ℝ => t⁻¹ • ((energyPhase h t x-1)*f.val x))
        (𝓝[≠] 0) (𝓝 ((-Complex.I)*((h x : ℂ)*f.val x))) := by
      simpa [energyPhase, sub_mul, mul_assoc] using hd
    have hz := (hd'.sub (tendsto_const_nhds (x := (-Complex.I)*((h x : ℂ)*f.val x)))).norm.pow 2
    simpa [F,q] using hz
  have hd := tendsto_integral_filter_of_dominated_convergence
    (fun x => 4*‖(h x : ℂ)*f.val x‖^2) (Eventually.of_forall hm)
    (Eventually.of_forall fun t => Eventually.of_forall (hb t)) hi
    (Eventually.of_forall ht)
  let v : ℝ → Lp ℂ 2 μ := fun t =>
    t⁻¹ • (energyAction μ h hh t f.val - f.val) - (-Complex.I • energyOperator μ h f)
  have hv (t : ℝ) : v t =ᵐ[μ] q t := by
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (energyAction μ h hh t f.val - f.val))
      (-Complex.I • energyOperator μ h f),
      Lp.coeFn_smul (t⁻¹) (energyAction μ h hh t f.val-f.val),
      Lp.coeFn_sub (energyAction μ h hh t f.val) f.val,
      Lp.coeFn_smul (-Complex.I) (energyOperator μ h f),
      energyOperator_ae μ h f, energyAction_ae μ h hh t f.val]
      with x hsub hsm hdiff hi hH hU
    dsimp only [v]
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hsm, hi]
    simp only [Pi.smul_apply]
    rw [hdiff]
    simp only [Pi.sub_apply]
    rw [hH,hU]
    simp only [q, sub_mul, one_mul, smul_eq_mul]
  have hn (t : ℝ) : ‖v t‖^2 = ∫ x, F t x ∂μ := by
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hv t] with x hx
    simp only [hx,F]
  have hd' : Tendsto (fun t => ‖v t‖^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hn,integral_zero] using hd
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hd'
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [v, zero_add, energyAction_zero, Function.comp_def,
    Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs

/-- Evolution preserves the maximal Hamiltonian domain. -/
theorem energyAction_mem_domain (t : ℝ) (f : (energyOperator μ h).domain) :
    energyAction μ h hh t f.val ∈ (energyOperator μ h).domain := by
  have hm := energyPhase_memLp μ h hh t (energyOperator μ h f)
  apply hm.ae_eq
  filter_upwards [energyOperator_ae μ h f,energyAction_ae μ h hh t f.val] with x hH hU
  rw [hH,hU]
  ring

theorem energyOperator_commutes (t : ℝ) (f : (energyOperator μ h).domain) :
    energyOperator μ h ⟨energyAction μ h hh t f.val,energyAction_mem_domain μ h hh t f⟩ =
      energyAction μ h hh t (energyOperator μ h f) := by
  apply Lp.ext
  filter_upwards [energyOperator_ae μ h
      ⟨energyAction μ h hh t f.val,energyAction_mem_domain μ h hh t f⟩,
    energyAction_ae μ h hh t f.val,energyAction_ae μ h hh t (energyOperator μ h f),
    energyOperator_ae μ h f] with x hleft hU hright hH
  rw [hleft,hright,hH,hU]
  ring

/-- The actual strong Schrödinger derivative holds at every real time. -/
theorem energyAction_hasDerivAt (t : ℝ) (f : (energyOperator μ h).domain) :
    HasDerivAt (fun s : ℝ => energyAction μ h hh s f.val)
      (-Complex.I • energyOperator μ h
        ⟨energyAction μ h hh t f.val,energyAction_mem_domain μ h hh t f⟩) t := by
  have hd := energyAction_hasDerivAt_zero μ h hh
    ⟨energyAction μ h hh t f.val,energyAction_mem_domain μ h hh t f⟩
  rw [show (0 : ℝ) = t-t by ring] at hd
  have hi : HasDerivAt (fun s : ℝ => s-t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
  have hd' := hd.scomp (h := fun s : ℝ => s-t) t hi
  convert hd' using 1
  · funext s
    dsimp only [Function.comp_def,id_eq]
    rw [← energyAction_group]
    simp
  · simp


end
end TongWorld
