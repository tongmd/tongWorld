import TongWorld.DuoMatch
import TongWorld.DuoNinth
import TongWorld.DuoDetect

/-! # Two uniform bounds from a finite family of windows -/

namespace TongWorld.ArithmeticCuts.Pencil
open Duo
variable {n R d : ℕ}

set_option maxHeartbeats 900000

theorem eight_criterion (K : Type*) [Field K] (hn : R+8 ≤ n) (hd : R ≤ d+8) :
    DuoCriterion n R d K := by
  intro t X S ht hu hx hs hx' hs' htie
  have hb : R-t ≤ 6 := by omega
  generalize heq : R-t = q at hb
  interval_cases q
  · exact window_options ht hx hs hx' hs' htie window_8_8_0
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_9_7_1
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_10_6_2
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_11_5_3
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_12_4_4
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_13_3_5
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · by_cases he : t+14=n
    · exact window_options ht hx hs hx' hs' htie window_14_2_6
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (fun _ => he)
    · exact window_options ht hx hs hx' hs' htie window_15_2_6
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)

theorem nine_criterion (K : Type*) [Field K] (hn : R+10 ≤ n) (hd : R ≤ d+9) :
    DuoCriterion n R d K := by
  intro t X S ht hu hx hs hx' hs' htie
  have hb : R-t ≤ 7 := by omega
  generalize heq : R-t = q at hb
  interval_cases q
  · exact window_options ht hx hs hx' hs' htie window_9_9_0
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_10_8_1
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_11_7_2
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_12_6_3
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_13_5_4
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_14_4_5
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact window_options ht hx hs hx' hs' htie window_16_3_6
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)
  · by_cases he : t+17=n
    · exact window_options ht hx hs hx' hs' htie window_17_2_7
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (fun _ => he)
    · exact window_options ht hx hs hx' hs' htie window_18_2_7
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by simp)

end TongWorld.ArithmeticCuts.Pencil
