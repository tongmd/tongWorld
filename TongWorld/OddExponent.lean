import TongWorld.OddPeel
import TongWorld.OddRepresentatives
import TongWorld.OddFactors
import TongWorld.OddUpper
import TongWorld.PrimeSlices

/-! # The two-product exponent at every odd prime order -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {m r : ℕ}

/-- A split period attains the volume exponent even without a primality assumption. -/
theorem odd_split_exponent {l : ℕ} (hm : 2 ≤ m) (x : Fin (l+2) → ZMod m)
    (hx : (X^(2*(l+2)+1)-1 : Polynomial (ZMod m)) =
      (X-1) * ∏ i, (X^2 - C (x i)*X + 1)) :
    CycleGrowth (2*(l+2)+1) m 2 (2*l+3) 2 := by
  refine cycle_growth_bounds (by omega) (by decide) ?_ ?_
  · refine ⟨Real.exp (-1),Real.exp_pos _,fun ε he hu => ?_⟩
    have hf := (multi_minimum_spec (ZMod (2*(l+2)+1)) (by decide : 0 < 2)
      hm Nat.one_pos 0 he).1
    have hd := hf.1
    have h := multi_log_lower hm he hu hf
    rw [ZMod.card,Real.log_inv] at h
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast at h ⊢
    linarith only [h]
  obtain ⟨c,a,hc,ha,hl,hca,hp⟩ := odd_reps hm x hx
  obtain ⟨d₀,s,v,hd,hs,hv,h0⟩ := odd_decomposition c a ha hl hca Finset.univ _
    (odd_act_spike _ hp)
  refine odd_upper (a 0) (fun i : Fin l => a i.succ) s (v 0) (fun i => v i.succ)
    hm hd hc hs (hv _ (Finset.mem_univ _)) (fun i => hv _ (Finset.mem_univ _)) ?_
  intro k
  simpa only [Fin.sum_univ_succ,← sub_sub] using h0 k

/-- The short return condition for all prime divisors supplies the
simultaneous factorization at the full modulus. -/
theorem odd_factors_of_no_obstruction (hn : (2*r+1).Prime) (hm : 2 ≤ m)
    (ho : ¬ primeObstruction (2*r+1) m 2) :
    ∃ a : Fin r → ZMod m, (X^(2*r+1)-1 : Polynomial (ZMod m)) =
      (X-1) * ∏ i, (X^2 - C (a i)*X + 1) := by
  have hg (p : ℕ) (hp : p.Prime) (hd : p ∣ m) (hne : p ≠ 2*r+1) :
      p^2 ≡ 1 [MOD 2*r+1] := by
    by_contra h
    apply ho
    refine .inr ⟨p,hp,hd,hne,fun j hj hj' => ?_⟩
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
    · rw [pow_one]
      exact fun h1 => h (by simpa only [one_pow] using h1.pow 2)
    · exact h
  exact odd_factors hn hm (fun h => ho (.inl h)) hg

/-- Outside the obstruction, every nonramified prime factor has square
one modulo the order. This permits a simultaneous quadratic splitting. -/
theorem odd_unobstructed (hn : (2*r+1).Prime) (hr : 2 ≤ r) (hm : 2 ≤ m)
    (ho : ¬ primeObstruction (2*r+1) m 2) :
    CycleGrowth (2*r+1) m 2 (2*r-1) 2 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨x,hx⟩ := odd_factors_of_no_obstruction hn hm ho
  rw [show 2*(l+2)-1=2*l+3 by omega]
  exact odd_split_exponent hm x hx

/-- For every prime order N = 2r+1 ≥ 5 and every correction modulus,
the exponent is either (N−1)/2 or (N−2)/2, with uniform two-sided bounds
in the tolerance for each fixed N and m. -/
theorem prime_two_exponent (hn : (2*r+1).Prime) (hr : 2 ≤ r) (hm : 2 ≤ m) :
    (primeObstruction (2*r+1) m 2 → CycleGrowth (2*r+1) m 2 r 1) ∧
    (¬primeObstruction (2*r+1) m 2 → CycleGrowth (2*r+1) m 2 (2*r-1) 2) :=
  ⟨radial_exponent hn hr hm,odd_unobstructed hn hr hm⟩

end TongWorld.ArithmeticCuts
