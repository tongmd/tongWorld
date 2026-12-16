import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! # Extracting the powers of X from two nonzero factors -/

namespace TongWorld.ArithmeticCuts
open Polynomial

private theorem power_split_one {K : Type*} [Field K] {A : K[X]} (ha : A ≠ 0) :
    ∃ U : K[X], A = X ^ A.natTrailingDegree * U ∧ U.coeff 0 ≠ 0 := by
  have hd : X ^ A.natTrailingDegree ∣ A :=
    X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨U, hu⟩ := hd
  refine ⟨U, hu, ?_⟩
  rw [← coeff_X_pow_mul U A.natTrailingDegree 0, ← hu, zero_add]
  exact coeff_natTrailingDegree_ne_zero.mpr ha

/-- Extract the exact powers of X in both factors and identify the quotient
after cancelling the prescribed common power. -/
theorem power_split_factors {p n : ℕ} [Fact p.Prime] (A B G : (ZMod p)[X])
    (ha : A ≠ 0) (hb : B ≠ 0) (he : A * B = X ^ n * G) :
    ∃ i j : ℕ, ∃ U V : (ZMod p)[X],
      i ≤ A.natDegree ∧ j ≤ B.natDegree ∧ n ≤ i + j ∧
      A = X ^ i * U ∧ B = X ^ j * V ∧ G = X ^ (i + j - n) * (U * V) ∧
      U.coeff 0 ≠ 0 ∧ V.coeff 0 ≠ 0 := by
  obtain ⟨U, hu, hu₀⟩ := power_split_one ha
  obtain ⟨V, hv, hv₀⟩ := power_split_one hb
  have hs : n ≤ A.natTrailingDegree + B.natTrailingDegree := by
    rw [← natTrailingDegree_mul ha hb]
    exact le_natTrailingDegree (mul_ne_zero ha hb)
      (X_pow_dvd_iff.mp ⟨G, he⟩)
  refine ⟨_, _, U, V, natTrailingDegree_le_natDegree A, natTrailingDegree_le_natDegree B,
    hs, hu, hv, ?_, hu₀, hv₀⟩
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X : (ZMod p)[X]) ≠ 0))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hs, pow_add, mul_mul_mul_comm,
    ← hu, ← hv, he]

end TongWorld.ArithmeticCuts
