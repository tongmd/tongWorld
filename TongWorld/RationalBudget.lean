import TongWorld.RoundBudget
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Sqrt

/-! # Executable denominator and energy thresholds at rational squared tolerance -/

namespace TongWorld.ArithmeticCuts

/-- Integer grid energy available when the squared tolerance is a/b. -/
def integerAllowance (N a b d : ℕ) : ℕ := d^2*a*N/b

variable {m s N a b : ℕ} {ε : ℝ}

theorem integer_allowance (hb : 0 < b) (heq : ε^2 = (a:ℝ)/b) (d : ℕ) :
    integerAllowance N a b d = ⌊(d:ℝ)^2*(ε^2*N)⌋₊ := by
  have h : (d:ℝ)^2 * (ε^2*N) = ((d^2*a*N:ℕ):ℝ)/b := by
    rw [heq]
    push_cast
    field_simp
    ring
  rw [h, Nat.floor_div_eq_div]
  rfl

/-- The integer square root gives the largest denominator strictly
below the energy threshold. Round up separately in the two signed classes. -/
def signedSearch (m s N a b : ℕ) : ℕ :=
  let t := Nat.sqrt ((s*b-1)/(a*N))
  min (m * (t ⌈/⌉ m) + 1) (m * ((t+2) ⌈/⌉ m) - 1)

private theorem signed_above (hm : 0 < m) (t : ℕ) :
    IsLeast {d : ℕ | t < d ∧ (m ∣ d-1 ∨ m ∣ d+1)}
      (min (m * (t ⌈/⌉ m) + 1) (m * ((t+2) ⌈/⌉ m) - 1)) := by
  have hlo : t ≤ m * (t ⌈/⌉ m) := (ceilDiv_le_iff_le_mul hm).mp le_rfl
  have hhi : t+2 ≤ m * ((t+2) ⌈/⌉ m) := (ceilDiv_le_iff_le_mul hm).mp le_rfl
  constructor
  · rcases le_total (m * (t ⌈/⌉ m) + 1) (m * ((t+2) ⌈/⌉ m) - 1) with h | h
    · rw [min_eq_left h]
      exact ⟨by omega, Or.inl ⟨t ⌈/⌉ m, by omega⟩⟩
    · rw [min_eq_right h]
      exact ⟨by omega, Or.inr ⟨(t+2) ⌈/⌉ m, by omega⟩⟩
  · rintro d ⟨hd,⟨k,hk⟩ | ⟨k,hk⟩⟩
    · have hk' : t ⌈/⌉ m ≤ k := (ceilDiv_le_iff_le_mul hm).mpr (by omega)
      exact min_le_of_left_le (by have := Nat.mul_le_mul_left m hk'; omega)
    · have hk' : (t+2) ⌈/⌉ m ≤ k := (ceilDiv_le_iff_le_mul hm).mpr (by omega)
      exact min_le_of_right_le (by have := Nat.mul_le_mul_left m hk'; omega)

/-- A specification over the naturals, including equality at perfect squares. -/
theorem signedSearch_spec (hm : 2 ≤ m) (hs : 0 < s) (hn : 0 < N)
    (ha : 0 < a) (hb : 0 < b) :
    IsLeast {d : ℕ | 0 < d ∧ s*b ≤ d^2*a*N ∧ (m ∣ d-1 ∨ m ∣ d+1)}
      (signedSearch m s N a b) := by
  let t := Nat.sqrt ((s*b-1)/(a*N))
  have ht (d : ℕ) : t < d ↔ s*b ≤ d^2*a*N := by
    unfold t
    rw [Nat.sqrt_lt', Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hn), ← mul_assoc]
    have := Nat.mul_pos hs hb
    omega
  have hset : {d : ℕ | 0 < d ∧ s*b ≤ d^2*a*N ∧ (m ∣ d-1 ∨ m ∣ d+1)} =
      {d : ℕ | t < d ∧ (m ∣ d-1 ∨ m ∣ d+1)} := by
    ext d
    simp only [Set.mem_setOf_eq, ← ht d]
    exact ⟨fun h => h.2, fun h => ⟨(Nat.zero_le t).trans_lt h.1,h⟩⟩
  rw [hset]
  exact signed_above (by omega) t

/-- For rational squared tolerance the executable signed search returns
the same denominator as the real energy definition. -/
theorem signed_search (hm : 2 ≤ m) (hs : 0 < s) (hn : 0 < N)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (heq : ε^2 = (a:ℝ)/b) :
    signedSearch m s N a b = roundedBudget m s N ε false := by
  have hcrit (d : ℕ) (hd : 0 < d) :
      (s:ℝ) / (d:ℝ)^2 ≤ ε^2*N ↔ s*b ≤ d^2*a*N := by
    rw [div_le_iff₀ (by positivity), mul_comm (ε^2*N),
      ← Nat.le_floor_iff (by positivity : 0 ≤ (d:ℝ)^2*(ε^2*N)),
      ← integer_allowance hb heq, integerAllowance, Nat.le_div_iff_mul_le hb]
  have hres (d : ℕ) (hd : 0 < d) :
      ((m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1) ↔ (m ∣ d-1 ∨ m ∣ d+1) := by
    rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast,
      Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
  have hmin := signedSearch_spec hm hs hn ha hb
  refine le_antisymm (hmin.2 ?_) ?_
  · obtain ⟨hd,herr,hmod⟩ := roundedBudget_spec hm hs hn he false
    exact ⟨hd,(hcrit _ hd).mp herr,(hres _ hd).mp (by simpa using hmod)⟩
  · obtain ⟨hd,herr,hmod⟩ := hmin.1
    unfold roundedBudget
    apply Nat.sInf_le
    exact ⟨hd,(hcrit _ hd).mpr herr,((hres _ hd).mpr hmod).imp_right Or.inl⟩

end TongWorld.ArithmeticCuts
