import TongWorld.GreenHeatIntegral

/-! # Logarithmic asymptotics of the actual killed continuum heat kernel -/
namespace TongWorld
open MeasureTheory Set Filter

noncomputable def killedHeatGreen (d D mu r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), (4*Real.pi*D*s)^(-d/2)*
    Real.exp (-r^2/(4*D*s)-mu*s)

private theorem killed_heat_green_identity (d D mu r : ℝ) (hD : 0 < D) :
    killedHeatGreen d D mu r =
      (4*Real.pi*D)^(-d/2)*heatResolventIntegral (1-d/2) (r^2/(4*D)) mu := by
  unfold killedHeatGreen heatResolventIntegral
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hp : (1-d/2)-1 = -d/2 := by ring
  dsimp only
  rw [hp,Real.mul_rpow (show 0 ≤ 4*Real.pi*D by positivity) hs.le]
  have he : -r^2/(4*D*s)-mu*s = -(r^2/(4*D))/s-mu*s := by ring
  rw [he]
  ring

/-- The defining killed heat integral is integrable at both endpoints for
positive diffusion, killing rate, and spatial separation. -/
theorem killed_heat_green_integrable (d D mu r : ℝ)
    (hD : 0 < D) (hmu : 0 < mu) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (4*Real.pi*D*s)^(-d/2)*
      Real.exp (-r^2/(4*D*s)-mu*s)) (Ioi 0) := by
  have hi := (heat_resolvent_integral_bessel (1-d/2) (r^2/(4*D)) mu
    (by positivity) hmu).1 |>.const_mul ((4*Real.pi*D)^(-d/2))
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp : (1-d/2)-1 = -d/2 := by ring
  rw [hp,Real.mul_rpow (show 0 ≤ 4*Real.pi*D by positivity) hs.le]
  have he : -r^2/(4*D*s)-mu*s = -(r^2/(4*D))/s-mu*s := by ring
  rw [he]
  ring

/-- The continuum Green function has the actual large-distance logarithmic
prefactor (d-1)/2. An explicit radius-independent constant bounds the remainder
once r√(mu/D)≥1. Both D>0 and mu>0 are required. -/
theorem killed_heat_green_logarithmic_bound (d D mu r : ℝ)
    (hD : 0 < D) (hmu : 0 < mu) (hr : 0 < r)
    (hlarge : 1 ≤ r*Real.sqrt (mu/D)) :
    let m := Real.sqrt (mu/D)
    let c := (2*D*m)⁻¹
    |-Real.log (killedHeatGreen d D mu r)-r*m-(d-1)/2*Real.log r| ≤
      1+(1-d/2)^2+|Real.log Real.pi|/2+
        |Real.log 2+(1-d/2)*Real.log c-Real.log m/2|+
          |Real.log ((4*Real.pi*D)^(-d/2))| := by
  dsimp only
  let m := Real.sqrt (mu/D)
  let c := (2*D*m)⁻¹
  let A := (4*Real.pi*D)^(-d/2)
  let ν := 1-d/2
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos hmu hD)
  have hc : 0 < c := by dsimp [c]; positivity
  have hmr : 1 ≤ m*r := by simpa [m,mul_comm] using hlarge
  have hm2 : m^2 = mu/D := Real.sq_sqrt (div_nonneg hmu.le hD.le)
  have ha : m*c*r^2/2 = r^2/(4*D) := by dsimp [c]; field_simp; ring
  have hb : m/(2*c) = mu := by
    dsimp [c]
    field_simp
    nlinarith [(eq_div_iff hD.ne').mp hm2]
  have hid := (scaled_heat_resolvent_bessel ν (c*r) (m*r)
    (mul_pos hc hr) (mul_pos hm hr)).2
  have ha' : (m*r)*(c*r)/2 = r^2/(4*D) := by rw [← ha]; ring
  have hb' : (m*r)/(2*(c*r)) = mu := by
    rw [← hb]
    field_simp
    ring
  rw [ha',hb'] at hid
  have hK : 0 < modifiedBesselIntegral ν (m*r) :=
    (show 0 < Real.exp (-1)*Real.exp (-(m*r))/Real.sqrt (m*r) by positivity).trans_le
      (modified_bessel_two_sided ν (m*r) hmr).1
  have hH : 0 < heatResolventIntegral ν (r^2/(4*D)) mu := by rw [hid]; positivity
  have hA : 0 < A := by
    dsimp [A]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hbound := heat_resolvent_logarithmic_remainder ν c m r hc hm hr hmr
  rw [ha,hb] at hbound
  have he : -Real.log (killedHeatGreen d D mu r)-r*m-(d-1)/2*Real.log r =
      (-Real.log (heatResolventIntegral ν (r^2/(4*D)) mu)-m*r-(1/2-ν)*Real.log r)-Real.log A := by
    rw [killed_heat_green_identity d D mu r hD,Real.log_mul hA.ne' hH.ne']
    dsimp [ν,A]
    ring
  change |-Real.log (killedHeatGreen d D mu r)-r*m-(d-1)/2*Real.log r| ≤ _
  rw [he]
  exact (abs_sub _ _).trans (add_le_add_right hbound _)

/-- A literal big-O statement for the remainder of the actual Green integral. -/
theorem killed_heat_green_logarithmic_bigO (d D mu : ℝ) (hD : 0 < D) (hmu : 0 < mu) :
    (fun r : ℝ => -Real.log (killedHeatGreen d D mu r)-r*Real.sqrt (mu/D)-
      (d-1)/2*Real.log r) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  let m := Real.sqrt (mu/D)
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos hmu hD)
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨1+(1-d/2)^2+|Real.log Real.pi|/2+
    |Real.log 2+(1-d/2)*Real.log ((2*D*m)⁻¹)-Real.log m/2|+
    |Real.log ((4*Real.pi*D)^(-d/2))|,?_⟩
  filter_upwards [eventually_ge_atTop (1/m)] with r hr
  have hr0 : 0 < r := (one_div_pos.mpr hm).trans_le hr
  have hlarge : 1 ≤ r*m := (div_le_iff₀ hm).mp hr
  simpa only [Real.norm_eq_abs,abs_one,mul_one] using
    killed_heat_green_logarithmic_bound d D mu r hD hmu hr0 hlarge

end TongWorld
