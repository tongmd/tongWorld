import Mathlib.NumberTheory.Cyclotomic.Rat
import Mathlib.RingTheory.Multiplicity

/-! # A prime-square obstruction for convolution on a prime cycle -/

namespace TongWorld.ArithmeticCuts

open IsCyclotomicExtension NumberField
open scoped ENat

/-- A divisor of a prime power is itself a prime power up to a unit.
If its square divides a product, at least one factor must absorb the divisor. -/
private lemma square_dvd_product {A : Type*} [CommRing A] [IsDomain A]
    {π c x y : A} {n : ℕ} (hp : Prime π) (hd : c ∣ π ^ n) (h : c^2 ∣ x*y) :
    c ∣ x ∨ c ∣ y := by
  obtain ⟨k, _, ha⟩ := (dvd_prime_pow hp n).mp hd
  have hm : π^(k+k) ∣ x*y := by
    rw [pow_add]
    rw [sq] at h
    exact (mul_dvd_mul ha.symm.dvd ha.symm.dvd).trans h
  rw [pow_dvd_iff_le_emultiplicity, Nat.cast_add, emultiplicity_mul hp] at hm
  by_contra! hb
  have hx : emultiplicity π x < k := not_le.mp fun he =>
    hb.1 (ha.dvd.trans (pow_dvd_iff_le_emultiplicity.mpr he))
  have hy : emultiplicity π y < k := not_le.mp fun he =>
    hb.2 (ha.dvd.trans (pow_dvd_iff_le_emultiplicity.mpr he))
  exact not_lt_of_ge hm ((add_le_add hx.le le_rfl).trans_lt
    ((ENat.add_lt_add_iff_left (ENat.coe_ne_top k)).mpr hy))

/-- A nonzero vector modulo n stays nonzero modulo n in an integral power basis. -/
private lemma power_grid_primitive {A : Type*} [CommRing A] {n : ℕ}
    (B : PowerBasis ℤ A) (hd : B.dim = n-1) (x : Fin (n-1) → ℤ)
    (hx : ∃ j, (x j : ZMod n) ≠ 0) :
    ¬ (n : A) ∣ ∑ j, (x j : A) * B.gen ^ j.val := by
  rintro ⟨v, hv⟩
  obtain ⟨i, hi⟩ := hx
  let b := B.basis.reindex (finCongr hd)
  have hb (j : Fin (n-1)) : b j = B.gen ^ j.val := by
    rw [show b = _ from rfl, Basis.reindex_apply, B.basis_eq_pow]
    rfl
  have he : (∑ j, x j • b j) = (n : ℤ) • v := by
    simpa only [hb, zsmul_eq_mul, Int.cast_natCast] using hv
  apply hi
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  refine ⟨b.coord i v, ?_⟩
  have h := congrArg (b.coord i) he
  simp only [map_sum, map_smul, Basis.coord_apply, Basis.repr_self_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  exact h

/-- The n-th root of unity turns cyclic convolution into multiplication. -/
private lemma convolution_eval {n : ℕ} [NeZero n] {A : Type*} [CommRing A]
    (z : A) (hz : z^n = 1) (x y : Fin (n-1) → ℤ)
    (h : ∀ r : ZMod n, (n : ℤ)^2 ∣
      ∑ j, ∑ k, if (j.val : ZMod n) + (k.val : ZMod n) = r then x j * y k else 0) :
    (n : A)^2 ∣ (∑ j, (x j : A) * z ^ j.val) * (∑ k, (y k : A) * z ^ k.val) := by
  let c (r : ZMod n) : ℤ :=
    ∑ j, ∑ k, if (j.val : ZMod n) + (k.val : ZMod n) = r then x j * y k else 0
  have he : (∑ j, (x j : A) * z ^ j.val) * (∑ k, (y k : A) * z ^ k.val) =
      ∑ r : ZMod n, (c r : A) * z ^ r.val := by
    simp only [c, Int.cast_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Int.cast_ite, Int.cast_mul, Int.cast_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Nat.cast_add, ZMod.val_natCast,
      ← pow_eq_pow_mod _ hz, pow_add]
    ring
  rw [he]
  apply Finset.dvd_sum
  intro r _
  have hd : (n : A)^2 ∣ (c r : A) := by
    simpa only [Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast] using
      (Int.castRingHom A).map_dvd (show (n : ℤ)^2 ∣ c r from h r)
  exact dvd_mul_of_dvd_left hd _

/-- Two vectors on the first n−1 sites, both nonzero modulo a prime n,
cannot have identically vanishing cyclic convolution modulo n². -/
theorem prime_square_cut {n : ℕ} (hn : n.Prime) (x : Fin (n-1) → ℤ)
    (hx : ∃ j, (x j : ZMod n) ≠ 0) (y : Fin (n-1) → ℤ)
    (hy : ∃ k, (y k : ZMod n) ≠ 0) :
    ¬ ∀ z : ZMod n, (n : ℤ)^2 ∣
      ∑ j, ∑ k, if (j.val : ZMod n) + (k.val : ZMod n) = z then x j * y k else 0 := by
  intro h
  let p : ℕ+ := ⟨n, hn.pos⟩
  letI : Fact (p : ℕ).Prime := ⟨hn⟩
  letI : NeZero n := ⟨hn.ne_zero⟩
  let K := CyclotomicField p ℚ
  have hζ := zeta_spec p ℚ K
  let B := hζ.integralPowerBasis'
  have hd : B.dim = n - 1 := hζ.power_basis_int'_dim.trans (Nat.totient_prime hn)
  have hz : B.gen^n = 1 := by
    rw [show B.gen = hζ.toInteger from hζ.integralPowerBasis'_gen]
    exact hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hp : Prime (B.gen - 1) := by
    rw [show B.gen = hζ.toInteger from hζ.integralPowerBasis'_gen]
    exact hζ.zeta_sub_one_prime'
  have hr : (n : 𝓞 K) ∣ (B.gen - 1)^n := by
    have he := add_pow_prime_eq hn (B.gen - 1) 1
    rw [sub_add_cancel, hz, one_pow] at he
    exact ⟨-(∑ k ∈ Finset.Ioo 0 n, (B.gen-1)^k * 1^(n-k) * ↑(n.choose k / n)),
      by linear_combination -he⟩
  exact (square_dvd_product hp hr (convolution_eval B.gen hz x y h)).elim
    (power_grid_primitive B hd x hx) (power_grid_primitive B hd y hy)

end TongWorld.ArithmeticCuts
