import TongWorld.PrescribeGCD
import Mathlib.Data.Nat.Factorization.Basic

/-! # Simultaneous prime valuations and gcd classes for cyclic addition -/

namespace TongWorld.ArithmeticCuts

variable {N m L : ℕ}

/-- Prescribing the gcd with m² fixes the exact valuation at every
prime of m, since the target gcd divides m. -/
theorem cyclic_valuation_witness (hN : 2 ≤ N) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, CyclicFeasible N m d ε ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ m →
          padicValNat p d = padicValNat p (Nat.gcd N m)) ∧
        (d:ℝ)*ε^(N-1) ≤ C := by
  obtain ⟨C,hC,hgcd⟩ := cyclic_prescribed_gcd hN hm (M := m^2)
    (dvd_pow_self m (by decide)) (by positivity)
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hg,hb⟩ := hgcd ε he hu
  refine ⟨d,hf,fun p hp hpm => ?_,hb⟩
  have hm0 : m ≠ 0 := by omega
  have hpos := hp.factorization_pos_of_dvd hm0 hpm
  have h := congrArg (fun n : ℕ => n.factorization p) hg
  dsimp only at h
  rw [Nat.factorization_gcd hf.1.ne' (pow_ne_zero 2 hm0),
    Nat.factorization_gcd (by omega : N ≠ 0) hm0,
    pow_two,Nat.factorization_mul hm0 hm0,Finsupp.inf_apply,Finsupp.inf_apply,
    Finsupp.add_apply] at h
  rw [← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    Nat.factorization_gcd (by omega : N ≠ 0) hm0, Finsupp.inf_apply]
  omega

/-- There is no divisibility assumption on the auxiliary modulus L.
We first prescribe the gcd with mL and then take the gcd with L. -/
theorem cyclic_class_witness (hN : 2 ≤ N) (hm : 2 ≤ m) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, CyclicFeasible N m d ε ∧
        Nat.gcd d L = Nat.gcd (Nat.gcd N m) L ∧ (d:ℝ)*ε^(N-1) ≤ C := by
  obtain ⟨C,hC,hgcd⟩ := cyclic_prescribed_gcd hN hm (dvd_mul_right m L) (by positivity)
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hg,hb⟩ := hgcd ε he hu
  refine ⟨d,hf,?_,hb⟩
  rw [← hg, Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left L m)]

end TongWorld.ArithmeticCuts
