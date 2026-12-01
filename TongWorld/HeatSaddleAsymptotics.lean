import TongWorld.PhysicalConsequences

/-! # The large-distance limit of the actual minimizing heat scale -/
namespace TongWorld
open Filter
open scoped Topology

private theorem heatSaddle_scaled (a b c r : ℝ) (hr : 0 < r) :
    heatSaddle (a*r^2) b c / r =
      (Real.sqrt ((c/r)^2+4*b*a)-c/r)/(2*b) := by
  have hs : Real.sqrt (c^2+4*b*(a*r^2)) / r =
      Real.sqrt ((c/r)^2+4*b*a) := by
    calc
      _ = Real.sqrt (c^2+4*b*(a*r^2)) / Real.sqrt (r^2) := by rw [Real.sqrt_sq hr.le]
      _ = Real.sqrt ((c^2+4*b*(a*r^2))/(r^2)) := (Real.sqrt_div' _ (sq_nonneg r)).symm
      _ = _ := by
        congr 1
        field_simp
        <;> ring
  unfold heatSaddle
  rw [show (Real.sqrt (c^2+4*b*(a*r^2))-c)/(2*b)/r =
    (Real.sqrt (c^2+4*b*(a*r^2))/r-c/r)/(2*b) by ring]
  rw [hs]

/-- Limit of the explicit scale. For a>0, b>0, c≥0 it is the global
minimizer; the algebraic limit itself holds more generally. -/
theorem heat_saddle_distance_limit (a b c : ℝ) (hb : 0 < b) :
    Tendsto (fun r : ℝ => heatSaddle (a*r^2) b c / r) atTop
      (𝓝 (Real.sqrt (4*b*a)/(2*b))) := by
  have hz : Tendsto (fun r : ℝ => c/r) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop c
  have h := (((hz.pow 2).add_const (4*b*a)).sqrt.sub hz).div_const (2*b)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (heatSaddle_scaled a b c r hr).symm

/-- The logarithmic prefactor is sublinear at the minimizing scale, and the
full minimum cost per unit distance has its claimed finite limit. -/
theorem heat_minimum_cost_distance_limit (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun r : ℝ => heatPathCost (a*r^2) b c
      (heatSaddle (a*r^2) b c) / r) atTop (𝓝 (Real.sqrt (4*b*a))) := by
  let C := Real.sqrt (4*b*a)/(2*b)
  have hC : 0 < C := by dsimp [C]; positivity
  have hratio := heat_saddle_distance_limit a b c hb
  change Tendsto (fun r : ℝ => heatSaddle (a*r^2) b c / r) atTop (𝓝 C) at hratio
  have hsTop : Tendsto (fun r : ℝ => heatSaddle (a*r^2) b c) atTop atTop := by
    have h := hratio.pos_mul_atTop hC tendsto_id
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact div_mul_cancel₀ _ hr.ne'
  have hlog := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hsTop).mul hratio
  have hlog' : Tendsto (fun r : ℝ => Real.log (heatSaddle (a*r^2) b c) / r)
      atTop (𝓝 0) := by
    simp only [zero_mul] at hlog
    apply hlog.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hs := (heat_saddle_unique_minimum (a*r^2) b c (by positivity) hb hc).1
    exact div_mul_div_cancel₀ hs.ne'
  have h : Tendsto (fun r : ℝ => a/(heatSaddle (a*r^2) b c/r) +
      b*(heatSaddle (a*r^2) b c/r) + c*(Real.log (heatSaddle (a*r^2) b c)/r))
      atTop (𝓝 (a/C+b*C+c*0)) :=
    ((tendsto_const_nhds.div hratio hC.ne').add (hratio.const_mul b)).add (hlog'.const_mul c)
  have hlim : a/C+b*C+c*0 = Real.sqrt (4*b*a) := by
    have hs := Real.sq_sqrt (show 0 ≤ 4*b*a by positivity)
    have hs0 : Real.sqrt (4*b*a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [C]
    field_simp only [hb.ne', hs0]
    nlinarith [congrArg (fun z : ℝ => b*z) hs]
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hs := (heat_saddle_unique_minimum (a*r^2) b c (by positivity) hb hc).1
  unfold heatPathCost
  field_simp
  <;> ring

end TongWorld
