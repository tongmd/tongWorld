import TongWorld.SeedGlue
import TongWorld.SeedLocal
import TongWorld.ResidueMatch

/-! # Prescribing exactly the common divisor of period and modulus -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {n m L R : ℕ}

/-- At a repeated correction prime dividing n we use an exact degree
split and the derivative if the correction precision exceeds that of n.
There is no degree restriction at the other primes. -/
def SeedCondition (n m L R : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → p ∣ n → 2 ≤ k → p^k ∣ m → ¬ p^(k+1) ∣ m →
    L+R=n ∧ ¬ p^k ∣ n

theorem seed_condition_factor {a b : ℕ} (hc : Nat.Coprime a b)
    (h : SeedCondition n (a*b) L R) : SeedCondition n a L R := by
  intro p k hp hpn hk hd hnd
  have hpc := Nat.Coprime.of_dvd_left ((dvd_pow_self p (by omega : k ≠ 0)).trans hd) hc
  exact h p k hp hpn hk (dvd_mul_of_dvd_left hd b)
    fun he => hnd ((hpc.pow_left _).dvd_of_dvd_mul_right he)

/-- Seed prescriptions combine without multiplying the contribution
of a prime outside the period. -/
theorem seed_global [NeZero n] (hm : 2 ≤ m) (h : SeedCondition n m L R) (hw : WindowCover n m L R) :
    SeedCover n m L R (Nat.gcd n m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => omega
  | hp p k hp hk =>
    by_cases hpn : p ∣ n
    · by_cases he : k = 1
      · subst k
        rw [pow_one] at hw ⊢
        rw [Nat.gcd_eq_right hpn]
        exact seed_field hp hw
      obtain ⟨hl,hnd⟩ := h p k hp hpn (by omega) (dvd_refl _) (Nat.not_dvd_of_pos_of_lt
        (pow_pos hp.pos _) (Nat.pow_lt_pow_right hp.one_lt (by omega)))
      let a := n.factorization p
      let u := n / p^a
      have ha : a < k := lt_of_not_ge (mt
        (hp.pow_dvd_iff_le_factorization (NeZero.ne n)).mpr hnd)
      have hu : Nat.Coprime u p := (Nat.coprime_ordCompl hp (NeZero.ne n)).symm
      have hn : n=p^a*u := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hg : Nat.gcd n (p^k) = p^a := by
        rw [hn,mul_comm, Nat.gcd_mul_of_coprime_of_dvd (hu.pow_right _) (pow_dvd_pow _ ha.le)]
      rw [hg]
      exact seed_derivative hp ha ⟨u,hn,hu⟩ hl hw
    · have hc := (hp.coprime_iff_not_dvd.mpr hpn).symm.pow_right k
      rw [hc.gcd_eq_one]
      exact seed_unramified hm hc hw
  | h a b ha hb hc iha ihb =>
    have he : Nat.Coprime (a * Nat.gcd n a) (b * Nat.gcd n b) :=
      Nat.Coprime.of_dvd_left (mul_dvd_mul (dvd_refl a) (Nat.gcd_dvd_right n a))
        (Nat.Coprime.of_dvd_right (mul_dvd_mul (dvd_refl b) (Nat.gcd_dvd_right n b))
          (by simpa only [sq] using ((hc.pow_left 2).pow_right 2)))
    have h1 := iha ha (seed_condition_factor hc h)
      (window_cover_reduce ha (dvd_mul_right a b) hw)
    have h2 := ihb hb (seed_condition_factor hc.symm (by rwa [mul_comm]))
      (window_cover_reduce hb (dvd_mul_left b a) hw)
    rw [hc.gcd_mul]
    exact seed_glue
      (ha.trans_le (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))))
      (hb.trans_le (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))))
      he h1 h2

end TongWorld.ArithmeticCuts
