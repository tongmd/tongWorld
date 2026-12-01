import Mathlib

/-! # A quantitative low-momentum expansion of the actual relativistic energy
An exact algebraic remainder gives a global sixth-order error bound. -/
namespace TongWorld
open Filter Asymptotics
open scoped Topology

theorem sqrt_cubic_remainder (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ Real.sqrt (1+u) - 1 - u/2 + u^2/8 ∧
      Real.sqrt (1+u) - 1 - u/2 + u^2/8 ≤ u^3/16 := by
  let s := Real.sqrt (1+u)
  have hs : 1 ≤ s := by
    dsimp [s]
    exact Real.one_le_sqrt.mpr (by linarith)
  have hsq : s^2 = 1+u := Real.sq_sqrt (by linarith)
  have hden : 0 < s+1 := by linarith
  have he : s - 1 - u/2 + u^2/8 = (s-1)^3*(s+3)/8 := by
    rw [show u = s^2-1 by linarith]
    ring
  have hbound : (s+3) / (8*(s+1)^3) ≤ (1:ℝ)/16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ s^2+4*s+5 by positivity)]
  have hfrac : s - 1 - u/2 + u^2/8 = u^3*((s+3)/(8*(s+1)^3)) := by
    rw [he, show u = s^2-1 by linarith]
    field_simp
    ring
  constructor
  · rw [he]
    exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs) 3) (by linarith))
      (by norm_num)
  · rw [hfrac]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hbound (pow_nonneg hu 3)

noncomputable def relativisticEnergy (m c p : ℝ) : ℝ :=
  Real.sqrt (m^2*c^4+c^2*p^2)

theorem relativisticEnergy_rescaled (m c p : ℝ) (hm : 0 < m) (hc : 0 < c) :
    relativisticEnergy m c p = m*c^2*Real.sqrt (1+p^2/(m^2*c^2)) := by
  have hu : 0 ≤ p^2/(m^2*c^2) := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ 1+p^2/(m^2*c^2) by positivity)
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow, hs]
  field_simp
  ring

theorem relativisticEnergy_rationalized (m c p : ℝ) (hm : 0 < m) (hc : 0 < c) :
    relativisticEnergy m c p - m*c^2 =
      (p^2/m)/(Real.sqrt (1+p^2/(m^2*c^2))+1) := by
  rw [relativisticEnergy_rescaled m c p hm hc]
  have hs := Real.sq_sqrt (show 0 ≤ 1+p^2/(m^2*c^2) by positivity)
  have hd : Real.sqrt (1+p^2/(m^2*c^2))+1 ≠ 0 := by positivity
  apply (eq_div_iff hd).mpr
  calc
    _ = m*c^2*((Real.sqrt (1+p^2/(m^2*c^2)))^2-1) := by ring
    _ = m*c^2*(p^2/(m^2*c^2)) := by rw [hs]; ring
    _ = p^2/m := by field_simp; ring

theorem relativisticEnergy_sixth_order_bound (m c p : ℝ) (hm : 0 < m) (hc : 0 < c) :
    0 ≤ relativisticEnergy m c p - m*c^2 - p^2/(2*m) + p^4/(8*m^3*c^2) ∧
    relativisticEnergy m c p - m*c^2 - p^2/(2*m) + p^4/(8*m^3*c^2) ≤
      p^6/(16*m^5*c^4) := by
  have hu : 0 ≤ p^2/(m^2*c^2) := by positivity
  obtain ⟨hl,hr⟩ := sqrt_cubic_remainder (p^2/(m^2*c^2)) hu
  have hscale : 0 ≤ m*c^2 := by positivity
  have he : relativisticEnergy m c p - m*c^2 - p^2/(2*m) + p^4/(8*m^3*c^2) =
      m*c^2*(Real.sqrt (1+p^2/(m^2*c^2))-1-(p^2/(m^2*c^2))/2+
        (p^2/(m^2*c^2))^2/8) := by
    rw [relativisticEnergy_rescaled m c p hm hc]
    field_simp
    ring
  have he' : m*c^2*((p^2/(m^2*c^2))^3/16) = p^6/(16*m^5*c^4) := by
    field_simp
    ring
  rw [he]
  exact ⟨mul_nonneg hscale hl, by rw [← he']; exact mul_le_mul_of_nonneg_left hr hscale⟩

theorem relativisticEnergy_expansion (m c : ℝ) (hm : 0 < m) (hc : 0 < c) :
    (fun p => relativisticEnergy m c p - m*c^2 - p^2/(2*m) + p^4/(8*m^3*c^2))
      =O[𝓝 0] (fun p : ℝ => p^6) := by
  apply IsBigO.of_bound (1/(16*m^5*c^4))
  apply Filter.Eventually.of_forall
  intro p
  obtain ⟨hl,hr⟩ := relativisticEnergy_sixth_order_bound m c p hm hc
  rw [Real.norm_eq_abs, abs_of_nonneg hl, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ p^6)]
  convert hr using 1 <;> ring

end TongWorld
