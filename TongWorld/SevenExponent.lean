import TongWorld.SevenQuintic
import TongWorld.SevenBounds
import TongWorld.SevenDecompose
import TongWorld.SevenLinear
import TongWorld.SevenPeriods
import TongWorld.SevenSplit

/-! # Denominator exponents at the four middle ranks on seven labels -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {m : ℕ}

/-- In the absence of the larger obstruction the same decomposition
serves ranks three and four. Choose nonnegative lifts for the quartic. -/
private theorem seven_middle_grids (hm : 2 ≤ m) (ho : ¬sevenHigh m) :
    (∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^4 ∧
      MultiFeasible (fun i j : ZMod 7 => i+j) m 3 d (B/(t:ℝ)^3)) ∧
    (∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^1 ∧
      MultiFeasible (fun i j : ZMod 7 => i+j) m 4 d (B/(t:ℝ)^1)) := by
  obtain ⟨a,b,c,u,v,w,h⟩ := seven_split hm (fun h => ho (.inl h))
    (fun p hp hd _ h => ho (.inr ⟨p,hp,hd,h⟩))
  letI : NeZero m := ⟨by omega⟩
  let rep (x : ℤ) := (x : ZMod m).val
  have hr (x : ℤ) : (rep x : ZMod m) = x := ZMod.natCast_zmod_val _
  have h' (k : ℕ) : (m:ℤ) ∣
      sevenC a b c (sevenQ (rep u) (rep v) (rep w) 1 (cycleSpike 7)) k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [sevenC,sevenQ,Int.cast_mul,Int.cast_add,Int.cast_natCast,hr]
      using (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (h k)
  obtain ⟨c',d₀,s,f,hd,hs,hf,h0⟩ :=
    seven_decompose hm a b c (rep u) (rep v) (rep w) 1 h'
  exact ⟨seven_quartic_grid a b c' (rep u) (rep v) (rep w) s f hs hf h0 hm hd,
    seven_linear_grid a b c' (rep u) (rep v) (rep w) s f hs hf h0 hm hd⟩

/-- The only budgets at which the exponents can differ are two to five. -/
theorem seven_two (hm : 2 ≤ m) :
    (sevenLow m → CycleGrowth 7 m 2 3 1) ∧ (¬sevenLow m → CycleGrowth 7 m 2 5 2) := by
  constructor
  · intro h
    exact radial_exponent (r := 3) Nat.prime_seven (by decide) hm (seven_low_obstruction h)
  · intro h
    exact cycle_growth_bounds (by decide) (by decide)
      (seven_volume_lower hm (by decide) (by decide))
      (seven_two_upper hm (fun hd => h (.inl hd)) (fun p hp hd hne => by
        by_contra hres
        exact h (.inr ⟨p,hp,hd,hne,hres⟩)))

/-- For three or more terms, the additional prime classes 2 and 4 modulo
seven no longer cause a loss. -/
theorem seven_ordinary (hm : 2 ≤ m) (ho : ¬sevenHigh m) :
    CycleGrowth 7 m 3 4 3 ∧ CycleGrowth 7 m 4 1 1 ∧ CycleGrowth 7 m 5 1 1 := by
  obtain ⟨h₃,h₄⟩ := seven_middle_grids hm ho
  refine ⟨cycle_growth_bounds (by decide) (by decide)
      (seven_volume_lower hm (by decide) (by decide)) h₃,
    cycle_growth_bounds (by decide) (by decide) (seven_spacing_lower hm (by decide) (by decide)) h₄,
    cycle_growth_bounds (by decide) (by decide)
      (seven_spacing_lower hm (by decide) (by decide)) ?_⟩
  obtain ⟨C,B,hB,h⟩ := h₄
  refine ⟨C,B,hB,fun t ht => ?_⟩
  obtain ⟨d,hd,hf⟩ := h t ht
  exact ⟨d,hd,multi_promote (by decide) hf⟩

private theorem seven_period_bound {R p q b : ℕ} (hm : 2 ≤ m) (ho : sevenHigh m)
    (hR : 0 < R) (hR' : R ≤ 5)
    (hb : p*b=6) (hqb : q*b=R)
    (hu : ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^p ∧
      MultiFeasible (fun i j : ZMod 7 => i+j) m R d (B/(t:ℝ)^q)) :
    CycleGrowth 7 m R 6 R := by
  refine cycle_growth_bounds (by decide) hR
    (prime_slice_lower Nat.prime_seven hm hR (by omega) (seven_high_obstruction ho hR')) ?_
  obtain ⟨C,B,hB,h⟩ := hu
  refine ⟨C,B,hB,fun t ht => ?_⟩
  obtain ⟨d,hd,hf⟩ := h (t^b) (one_le_pow₀ ht)
  rw [← pow_mul,Nat.mul_comm b p,hb] at hd
  rw [Nat.cast_pow,← pow_mul,Nat.mul_comm b q,hqb] at hf
  exact ⟨d,hd,hf⟩

/-- A factor 49 or a prime of order six forces exponent 6/R
simultaneously at all four middle budgets. -/
theorem seven_exceptional (hm : 2 ≤ m) (ho : sevenHigh m) :
    CycleGrowth 7 m 2 3 1 ∧ CycleGrowth 7 m 3 6 3 ∧
    CycleGrowth 7 m 4 6 4 ∧ CycleGrowth 7 m 5 6 5 :=
  ⟨(seven_two hm).1 (seven_high_low ho),
    seven_period_bound (b := 3) hm ho (by decide) (by decide)
      (by decide) (by decide) (seven_three_periods hm),
    seven_period_bound (b := 2) hm ho (by decide) (by decide)
      (by decide) (by decide) (seven_four_periods hm),
    seven_period_bound (b := 1) hm ho (by decide) (by decide)
      (by decide) (by decide) (seven_five_periods hm)⟩

end TongWorld.ArithmeticCuts
