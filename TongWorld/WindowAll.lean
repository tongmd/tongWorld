import TongWorld.WindowMinimum
import TongWorld.WindowConvolution
import TongWorld.WindowPrepare

/-! # Denominator exponents for every cyclic table and every correction modulus -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {n m R L p k : ℕ} [NeZero n]

/-- Two short primitive vectors with zero cyclic convolution would
give a modular cover after removing polynomial units. -/
theorem window_pair_bound (hp : p.Prime) (hk : 0 < k) (hd : p^k ∣ m)
    (hR : R < n) (hl : L ≤ n) (hL : 0 < L) (ho : ¬ WindowCover n (p^k) (L-1) R)
    {d : ℕ} {ε : ℝ} (hf : MultiFeasible (fun i j : ZMod n => i+j) m R d ε) :
    1 ≤ (d:ℝ)^R * ((n:ℝ)*|ε|)^L := by
  letI : Fact p.Prime := ⟨hp⟩
  have hr : R+1 ≤ n := hR
  have hc : 1 ≤ (d:ℝ)^R *
      ((Fintype.card (ZMod n):ℝ)*|ε|)^Fintype.card (Fin L) := by
    refine flat_pair_power_lower (windowEmb hl) (windowEmb hr) hp hd
      (by rw [Fintype.card_fin]; omega) ?_ hf
    intro x hx y hy h
    have hv := window_convolution hl hr x y h
    obtain ⟨P,U,hp',hPL,hu,hx'⟩ := window_prepare hk _ (window_primitive hk x hx)
    obtain ⟨Q,V,hq',hQR,hv',hy'⟩ := window_prepare hk _ (window_primitive hk y hy)
    rw [hx',hy',mul_mul_mul_comm,(hu.mul hv').dvd_mul_right] at hv
    have h₁ := hPL.trans_lt (ofFn_natDegree_lt hL _)
    have h₂ := hQR.trans_lt (ofFn_natDegree_lt (Nat.succ_pos R) _)
    exact ho (window_pad_dvd (Nat.one_lt_pow hk.ne' hp.one_lt)
      P Q hp' (by omega) hq' (by omega) hv)
  rwa [ZMod.card,Fintype.card_fin] at hc

/-- This explicit lower constant is valid for every feasible grid,
including the case in which spacing determines the exponent. -/
theorem cycle_level_bound (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n)
    {d : ℕ} {ε : ℝ} (he : 0 < ε)
    (hf : MultiFeasible (fun i j : ZMod n => i+j) m R d ε) :
    1 ≤ (d:ℝ)^R * ((n:ℝ)*ε)^(cycleLevel n m R) := by
  have hn := NeZero.pos n
  obtain ⟨hle,_,hle'⟩ := cycle_level_spec hm hr hR
  rcases hle.eq_or_lt with heq|hlt
  · have hs := multi_spacing hm he (by rwa [ZMod.card]) hf
    rw [ZMod.card,div_le_iff₀ (by positivity)] at hs
    rw [← heq,← mul_pow]
    exact one_le_pow₀ (hs.trans_eq (by ring))
  obtain ⟨p,k,hp,hk,hd,ho⟩ := cycle_level_witness hm hlt
  have hb := window_pair_bound hp hk hd hR (by omega : cycleLevel n m R ≤ n)
    (hr.trans hlt) ho hf
  rwa [abs_of_pos he] at hb

/-- Every cyclic order, correction modulus and proper positive rank.
The least feasible degree gives both two-sided bounds and the limit. -/
theorem cycle_rank_growth (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    CycleGrowth n m R (cycleLevel n m R) R := by
  have hn := NeZero.pos n
  obtain ⟨hl,⟨P,Q,hp,hpl,hq,hqr,hd⟩,_⟩ := cycle_level_spec hm hr hR
  refine cycle_growth_bounds (hr.trans_le hl) hr ?_
    (window_upper hm hr hl P Q hp hpl hq hqr hd)
  refine ⟨1/(n:ℝ)^(cycleLevel n m R),by positivity,fun ε he _ => ?_⟩
  have h := cycle_level_bound hm hr hR he
    (multi_minimum_spec (ZMod n) hr hm Nat.one_pos 0 he).1
  rw [mul_pow] at h
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

end TongWorld.ArithmeticCuts
