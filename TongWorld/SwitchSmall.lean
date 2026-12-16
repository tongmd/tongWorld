import TongWorld.DuoMatch
import TongWorld.SwitchSix

/-! # Shifts for an eleven-position gain with at most six omissions -/

namespace TongWorld.ArithmeticCuts.Pencil
open Duo TriCut Module

set_option maxHeartbeats 900000

/-- The first six windows use only eleven positions beyond the omissions.
The case of six omissions uses a twelfth position. None uses the top tie. -/
theorem small_eleven {n t d R : ℕ} {K : Type*} [Field K] {X S : Submodule K (V n K)}
    (ht : t ≤ R) (hu : 2 ≤ t-d) (hq : R-t ≤ 6) (hk : R+12 ≤ n) (hr : R ≤ d+11)
    (hx : n-R ≤ finrank K X) (hs : n-R ≤ finrank K S)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (htie : PreferMissing X S t) :
    Options (Pivot X) (Pivot S) t (t-d) := by
  have hgain : R-t + (t-d) ≤ 11 := by
    clear hq
    omega
  clear hr hu
  generalize heq : R-t = q at hq
  interval_cases q
  · exact window_options ht hx hs hx' hs' htie window_11_11_0
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_12_10_1
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_13_9_2
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_14_8_3
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_15_7_4
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_16_6_5
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_18_5_6
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)

end TongWorld.ArithmeticCuts.Pencil
