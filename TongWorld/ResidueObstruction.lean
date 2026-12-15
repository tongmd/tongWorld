import TongWorld.ResidueCover

/-! # A splitting obstruction at the characteristic of a prime power cycle -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- Over the residue field all roots of the cycle coalesce at one.
A factor of smaller degree must leave this root in its multiplier. -/
private theorem residue_multiplier_zero {p t n : ℕ} [Fact p.Prime]
    (hn : n = p^t) {A U : Polynomial (ZMod p)} (ha : A.Monic) (hl : A.natDegree < n)
    (h : X^n-1 ∣ A*U) : U.eval 1 = 0 := by
  have he : (X-C (1 : ZMod p))^n = X^n-1 := by rw [hn,C_1,sub_pow_char_pow,one_pow]
  by_contra hu
  have hnd : ¬ X-C (1 : ZMod p) ∣ U := fun hd => hu (dvd_iff_isRoot.mp hd)
  rw [← he] at h
  have hd := (prime_X_sub_C _).pow_dvd_of_dvd_mul_right n hnd h
  have hle := natDegree_le_of_dvd hd ha.ne_zero
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hle
  exact (not_le_of_gt hl) hle

/-- A split of a constant nonzero modulo p requires at least one
factor of degree p^t or higher. This concerns the splitting condition alone. -/
theorem split_power_obstruction {p t n g L R d : ℕ} (hp : p.Prime) (hn : n = p^t)
    (hg : p ∣ g)
    (hd : ¬ p ∣ d) (hl : L < n) (hr : R < n) : ¬ SplitCover n g L R d := by
  letI : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom (dvd_mul_of_dvd_left hg d) (ZMod p)
  rintro ⟨P,Q,W,hP,dP,hQ,dQ,h₁,h₂⟩
  have hz : (W.map φ).eval 1 = 0 := by
    apply residue_multiplier_zero hn (hP.map φ) (by rw [hP.natDegree_map,dP]; exact hl)
    simpa only [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,
      Polynomial.map_mul] using Polynomial.map_dvd φ h₁
  have hz' : (C (d : ZMod p) - W.map φ).eval 1 = 0 := by
    apply residue_multiplier_zero hn (hQ.map φ) (by rw [hQ.natDegree_map,dQ]; exact hr)
    have hm := Polynomial.map_dvd φ h₂
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,
      Polynomial.map_mul,Polynomial.map_sub,map_C,_root_.map_natCast φ] at hm
    exact hm
  rw [eval_sub,eval_C,hz,sub_zero] at hz'
  exact hd ((ZMod.natCast_zmod_eq_zero_iff_dvd d p).mp hz')

theorem split_cover_obstruction {p g L R d : ℕ} (hp : p.Prime) (hg : p ∣ g)
    (hd : ¬ p ∣ d) (hl : L < p) (hr : R < p) : ¬ SplitCover p g L R d :=
  split_power_obstruction hp (pow_one p).symm hg hd hl hr

end TongWorld.ArithmeticCuts
