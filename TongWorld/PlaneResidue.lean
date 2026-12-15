import TongWorld.PlaneClasses

/-! # Residue classes separating the two abelian groups of order p² -/

namespace TongWorld.ArithmeticCuts

private theorem prime_square_gcd_dvd {p n r : ℕ} (hp : p.Prime) :
    Nat.gcd (p^2) n ∣ r ↔ (p ∣ n → p ∣ r) ∧ (p^2 ∣ n → p^2 ∣ r) := by
  constructor
  · intro h
    exact ⟨fun h₁ => (Nat.dvd_gcd (dvd_pow_self p (by decide : 2 ≠ 0)) h₁).trans h,
      fun h₂ => (Nat.dvd_gcd (dvd_refl _) h₂).trans h⟩
  · rintro ⟨h₁,h₂⟩
    have hn := Nat.gcd_dvd_right (p^2) n
    obtain ⟨k,hk,hg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^2) n)
    rw [hg] at hn ⊢
    interval_cases k
    · simp
    · simpa only [pow_one] using h₁ (by simpa only [pow_one] using hn)
    · exact h₂ hn

/-- The plane and cyclic exponents differ exactly when m and r have
p-adic valuation one and the period is divisible by p². -/
theorem plane_separation_iff {p m L r : ℕ} [Fact p.Prime] :
    (planeExponent p m L r ≠ classExponent (p^2) m L r) ↔
      (p ∣ m ∧ ¬ p^2 ∣ m) ∧ p^2 ∣ L ∧ p ∣ r ∧ ¬ p^2 ∣ r := by
  have hp : p.Prime := Fact.out
  have hpp : p ∣ p^2 := dvd_pow_self p (by decide)
  have hne : p^2 ≠ p^2-1 := by
    have : 0 < p^2 := pow_pos hp.pos 2
    omega
  unfold planeExponent classExponent
  simp only [Nat.gcd_assoc, prime_square_gcd_dvd hp, Nat.dvd_gcd_iff]
  constructor
  · intro h
    by_cases hpm : p ∣ m
    · have hpr : p ∣ L → p ∣ r := by
        intro hl
        by_contra hr
        simp [hpm,hl,hr] at h
      have hpL : p^2 ∣ L := by
        by_contra hl
        by_cases hl₁ : p ∣ L
        · simp [hl,hpr hl₁] at h
        · simp [hl,hl₁] at h
      have hr := hpr (hpp.trans hpL)
      refine ⟨⟨hpm,?_⟩,hpL,hr,?_⟩
      · intro hm
        simp [hpm,hm,hpL,hr] at h
      · intro hr'
        simp [hr,hr'] at h
    · have hm : ¬ p^2 ∣ m := fun h => hpm (hpp.trans h)
      simp [hpm,hm] at h
  · rintro ⟨⟨hm,hm'⟩,hl,hr,hr'⟩
    simp [hm,hm',hl,hr,hr',hne]

end TongWorld.ArithmeticCuts
