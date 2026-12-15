import TongWorld.WindowTest
import TongWorld.WindowGrowth
import TongWorld.WindowLocal

/-! # The exact exponent from the first feasible local degree -/

namespace TongWorld.ArithmeticCuts

variable {n m R : ℕ} [NeZero n]

/-- This lower bound does not require separability. If the least
degree exceeds R, decreasing it by one fails at some prime. -/
theorem window_level_lower (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)^R * ε^(windowLevel n m R) := by
  have h := window_test (m:=m) hr hR
  rcases h.1.eq_or_lt with he|hlt
  · rw [← he]
    have hn := NeZero.pos n
    refine ⟨(1/(n:ℝ))^R,by positivity,fun ε hε _ => ?_⟩
    have hf := (multi_minimum_spec (ZMod n) hr hm Nat.one_pos 0 hε).1
    have hs := multi_spacing hm hε (by rwa [ZMod.card]) hf
    rw [ZMod.card] at hs
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hs R
  have hl := window_least (m:=m) (window_linear hr hR)
  have hn : ¬ WindowTest n m R (windowLevel n m R - 1) :=
    fun hh => (by have := window_least hh; omega)
  unfold WindowTest at hn
  have hn' := mt (And.intro (show R ≤ windowLevel n m R - 1 by omega)) hn
  push_neg at hn'
  obtain ⟨p,hp,hd,ho⟩ := hn'
  refine window_cut_lower hm hr (by omega) hp hd ?_
  intro A B ha hb he hb'
  have := ho A B ha hb he hb'
  omega

/-- When each prime common to n and m occurs only once in m,
the local degree bound is attained uniformly at every scale. -/
theorem window_level_growth (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n)
    (hc : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p^2 ∣ m) :
    CycleGrowth n m R (windowLevel n m R) R := by
  have h := window_test (m:=m) hr hR
  obtain ⟨P,Q,hp,hpl,hq,hqr,he⟩ := window_test_cover (NeZero.pos n) hm hc h
  exact cycle_growth_bounds (hr.trans_le h.1) hr (window_level_lower hm hr hR)
    (window_upper hm hr h.1 P Q hp hpl hq hqr he)

/-- At prime order a repeated copy of the characteristic forces the
first n−1 slices. At rank n−1 the spacing estimate already gives this. -/
noncomputable def primeLevel (n m R : ℕ) : ℕ :=
  if n^2 ∣ m then n-1 else windowLevel n m R

theorem prime_rank_growth (hn : n.Prime) (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    CycleGrowth n m R (primeLevel n m R) R := by
  unfold primeLevel
  split_ifs with hd
  · by_cases he : R = n-1
    · have h : n-R ≤ R := by omega
      have hx := window_endpoint_growth hm hr hR (.inr he)
      rw [max_eq_right h] at hx
      rwa [← he]
    exact window_obstruction_growth hn hm hr (by omega) (.inl hd)
  apply window_level_growth hm hr hR
  intro p hp hpn
  rwa [(Nat.prime_dvd_prime_iff_eq hp hn).mp hpn]

end TongWorld.ArithmeticCuts
