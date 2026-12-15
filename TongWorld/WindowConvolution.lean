import TongWorld.WindowCut

/-! # Convolution of two windows modulo a prime power -/

namespace TongWorld.ArithmeticCuts
open Polynomial

private theorem window_eval_int {L b : ℕ} (F : Polynomial (ZMod b)) (x : Fin L → ℤ) :
    AdjoinRoot.mk F (ofFn L (fun i => (x i : ZMod b))) =
      ∑ i, (x i : AdjoinRoot F) * AdjoinRoot.mk F X ^ i.val := by
  rw [ofFn_eq_sum_monomial]
  simp only [← C_mul_X_pow_eq_monomial,map_sum,map_mul,map_pow,map_intCast]

/-- Vanishing cyclic convolution modulo a prime power gives divisibility
by the period polynomial over the same residue ring. -/
theorem window_convolution {n L R p k : ℕ} [NeZero n] (hl : L ≤ n) (hr : R ≤ n)
    (x : Fin L → ℤ) (y : Fin R → ℤ)
    (h : ∀ z : ZMod n, (p:ℤ)^k ∣
      ∑ i, ∑ j, if windowEmb hl i + windowEmb hr j = z then x i * y j else 0) :
    X^n - 1 ∣ ofFn L (fun i => (x i:ZMod (p^k))) * ofFn R (fun j => (y j:ZMod (p^k))) := by
  let F := (X^n-1 : Polynomial (ZMod (p^k)))
  let z := AdjoinRoot.mk F X
  have hz : z^n = 1 := by
    have hF : AdjoinRoot.mk F (X^n-1) = 0 := AdjoinRoot.mk_self
    rw [map_sub,map_pow,map_one] at hF
    exact sub_eq_zero.mp hF
  let c (r : ZMod n) : ℤ := ∑ i, ∑ j,
    if (i.val:ZMod n) + (j.val:ZMod n) = r then x i * y j else 0
  rw [← AdjoinRoot.mk_eq_zero,map_mul,window_eval_int,window_eval_int]
  trans ∑ r : ZMod n, (c r : AdjoinRoot F) * z ^ r.val
  · simp only [c,Int.cast_sum,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Int.cast_ite,Int.cast_mul,Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,← Nat.cast_add,ZMod.val_natCast,← pow_eq_pow_mod _ hz,pow_add]
    change ((x i : AdjoinRoot F) * z ^ i.val) * ((y j : AdjoinRoot F) * z ^ j.val) = _
    ring
  · refine Finset.sum_eq_zero fun r _ => ?_
    have hc : (c r : ZMod (p^k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
      exact h r
    have hc' := congrArg (AdjoinRoot.of F) hc
    rw [map_intCast,map_zero] at hc'
    rw [hc',zero_mul]

/-- A coefficient that survives modulo p also witnesses the nonzero
reduction of the polynomial modulo p. -/
theorem window_primitive {L p k : ℕ} (hk : 0 < k) (x : Fin L → ℤ)
    (hx : ∃ j, (x j:ZMod p) ≠ 0) :
    (ofFn L (fun i => (x i:ZMod (p^k)))).map
      (ZMod.castHom (dvd_pow (dvd_refl p) hk.ne') (ZMod p)) ≠ 0 := by
  obtain ⟨j,hj⟩ := hx
  intro h
  apply hj
  simpa only [coeff_map,ofFn_coeff_eq_val_of_lt _ j.isLt,map_intCast,coeff_zero] using
    congrArg (fun P : Polynomial (ZMod p) => P.coeff j.val) h

end TongWorld.ArithmeticCuts
