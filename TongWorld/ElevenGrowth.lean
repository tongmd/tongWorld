import TongWorld.ElevenSplit
import TongWorld.WindowGrowth

/-! # Growth at every proper positive rank on the eleven-cycle -/

namespace TongWorld.ArithmeticCuts

/-- At order eleven the prime obstruction determines both the uniform
power bounds and the logarithmic limit at every proper positive rank. -/
theorem eleven_growth {m R : ℕ} (hm : 2 ≤ m) (hr : 0 < R) (hR : R < 11) :
    (primeObstruction 11 m R → CycleGrowth 11 m R 10 R) ∧
    (¬primeObstruction 11 m R → CycleGrowth 11 m R (max (11-R) R) R) := by
  by_cases he : R = 1 ∨ R = 11-1
  · have h := window_endpoint_growth hm hr hR he
    refine ⟨fun _ => ?_,fun _ => h⟩
    rwa [show max (11-R) R = 10 by omega] at h
  refine ⟨window_obstruction_growth Nat.prime_eleven hm hr (by omega),?_⟩
  intro ho
  by_cases hs : R ≤ 4
  · have h2 := (eleven_small_obstruction (by omega) hs).not.mp ho
    have hsplit : OddSplit 5 m := odd_factors_of_no_obstruction (r := 5) Nat.prime_eleven hm h2
    exact odd_split_all_growth (r := 5) hm hr hR hsplit
  have h5 := (eleven_large_obstruction (by omega) (by omega : R ≤ 9)).not.mp ho
  obtain ⟨P,Q,hp,dp,hq,dq,h⟩ := eleven_split hm h5
  exact window_cover_growth hm hr hR (window_pad hm P Q hp (by omega) hq (by omega) h)

end TongWorld.ArithmeticCuts
