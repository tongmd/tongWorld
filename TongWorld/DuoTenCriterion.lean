import TongWorld.DuoMatch
import TongWorld.DuoTenth

/-! # A tenth position for kernels of dimension at least twelve -/

namespace TongWorld.ArithmeticCuts.Pencil
open Duo
variable {n R d : ℕ}

set_option maxHeartbeats 900000

theorem ten_criterion (K : Type*) [Field K] (hn : R+12 ≤ n) (hd : R ≤ d+10) :
    DuoCriterion n R d K := by
  intro t X S ht hu hx hs hx' hs' htie
  have hb : R-t ≤ 8 := by omega
  generalize heq : R-t = q at hb
  interval_cases q
  · exact window_options ht hx hs hx' hs' htie window_10_10_0
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_11_9_1
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_12_8_2
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_13_7_3
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_14_6_4
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_15_5_5
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_17_4_6
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_19_3_7
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_20_2_8
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)

end TongWorld.ArithmeticCuts.Pencil
