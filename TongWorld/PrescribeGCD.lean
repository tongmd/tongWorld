import TongWorld.ShiftedRepunit
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Associated

/-! # Exact common factors for cyclic denominators at high precision -/

namespace TongWorld.ArithmeticCuts

variable {N m M : ℕ}

/-- Divide out gcd(N,m). Include in the multiplier precisely those
prime divisors of M that do not divide the reduced first argument. -/
theorem prescribe_gcd (hN : 0 < N) (hmM : m ∣ M) (hM : 0 < M) :
    ∃ h : ℕ, m ∣ h ∧ Nat.gcd (N+h) M = Nat.gcd N m := by
  let g := Nat.gcd N m
  let a := N/g
  let b := m/g
  have hab : Nat.Coprime a b :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left m hN)
  let S := M.primeFactors.filter fun p => ¬ p ∣ a
  let k := ∏ p ∈ S, p
  have hc : Nat.Coprime (a+b*k) M := by
    refine Nat.coprime_of_dvd fun p hp hsum hpM => ?_
    by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa h hab
      have hpk := (hp.dvd_mul.mp ((Nat.dvd_add_iff_right hpa).mpr hsum)).resolve_left hpb
      obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finset_prod_iff (fun q => q)).mp hpk
      obtain ⟨hqM,hqa⟩ := Finset.mem_filter.mp hq
      have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqM)).mp hpq
      exact hqa (heq ▸ hpa)
    · have hpS : p ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpM,hM.ne'⟩,hpa⟩
      have hpk : p ∣ k := Finset.dvd_prod_of_mem (fun q => q) hpS
      exact hpa ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpk b)).mpr hsum)
  have hga : g*a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N m)
  have hgb : g*b = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right N m)
  have hgM : g ∣ M := (Nat.gcd_dvd_right N m).trans hmM
  refine ⟨m*k,dvd_mul_right _ _,?_⟩
  rw [show N + m*k = g*(a+b*k) by rw [mul_add, ← mul_assoc,hga,hgb],
    hc.gcd_mul_right_cancel, Nat.gcd_eq_left hgM]

/-- Against any fixed multiple of m the cyclic denominator need only
share gcd(N,m), while retaining the exponent N−1. -/
theorem cyclic_prescribed_gcd (hN : 2 ≤ N) (hm : 2 ≤ m)
    (hmM : m ∣ M) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, CyclicFeasible N m d ε ∧ Nat.gcd d M = Nat.gcd N m ∧
        (d:ℝ)*ε^(N-1) ≤ C := by
  obtain ⟨h,hh,hg⟩ := prescribe_gcd (by omega : 0 < N) hmM hM
  obtain ⟨C,hC,hshift⟩ := shifted_repunit hN hm hh hmM hM
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hres,hb⟩ := hshift ε he hu
  exact ⟨d,hf,hres.gcd_eq.trans hg,hb⟩

end TongWorld.ArithmeticCuts
