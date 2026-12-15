import TongWorld.TorsionProfile
import TongWorld.TorsionPeriod

/-! # A finite test for equality of torsion exponent profiles -/

namespace TongWorld.ArithmeticCuts

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]

/-- Both the multiplier and the residue may be replaced by their gcd
with the period when the period is the group order. -/
private theorem reduce_profile (m r : ℕ) :
    torsionExponent I m (Fintype.card I) r =
      torsionExponent I (Nat.gcd m (Fintype.card I)) (Fintype.card I)
        (Nat.gcd r (Fintype.card I)) := by
  unfold torsionExponent
  rw [torsion_reduce I m]
  simp only [Nat.dvd_gcd_iff,Nat.gcd_dvd_right,and_true]

variable (K : Type*) [Fintype K] [DecidableEq K] [AddCommGroup K]

/-- Testing just the divisors of the common order in both positions
determines the finite abelian group up to additive isomorphism. -/
theorem finite_profile_iff (h : Fintype.card I = Fintype.card K) :
    (∀ m : ℕ, 2 ≤ m → m ∣ Fintype.card I → ∀ r : ℕ, r ∣ Fintype.card I →
      torsionExponent I m (Fintype.card I) r = torsionExponent K m (Fintype.card I) r) ↔
      Nonempty (I ≃+ K) := by
  rw [← torsion_profile_iff I K h]
  constructor
  · intro hp m hm r
    have hk := reduce_profile K m r
    rw [← h] at hk
    rw [reduce_profile I m r,hk]
    have hpos : 0 < Nat.gcd m (Fintype.card I) := Nat.gcd_pos_of_pos_right _ Fintype.card_pos
    by_cases hd : 2 ≤ Nat.gcd m (Fintype.card I)
    · exact hp _ hd (Nat.gcd_dvd_right _ _) _ (Nat.gcd_dvd_right _ _)
    · have hone : Nat.gcd m (Fintype.card I) = 1 := by omega
      rw [hone]
      simp only [torsionExponent,torsion_one,h]
  · exact fun hp m hm _ r _ => hp m hm r

/-- The residue equal to the common order always gives the smaller
exponent. Only proper divisors are needed in the residue position. -/
theorem finite_proper_profile_iff (h : Fintype.card I = Fintype.card K) :
    (∀ m : ℕ, 2 ≤ m → m ∣ Fintype.card I → ∀ r : ℕ, r ∣ Fintype.card I →
      r < Fintype.card I →
      torsionExponent I m (Fintype.card I) r = torsionExponent K m (Fintype.card I) r) ↔
      Nonempty (I ≃+ K) := by
  rw [← finite_profile_iff I K h]
  constructor
  · intro hp m hm hmd r hr
    rcases (Nat.le_of_dvd Fintype.card_pos hr).eq_or_lt with he | hlt
    · subst r
      unfold torsionExponent
      rw [if_pos (Nat.gcd_dvd_right _ _),if_pos (Nat.gcd_dvd_right _ _),h]
    · exact hp m hm hmd r hr hlt
  · exact fun hp m hm hmd r hr _ => hp m hm hmd r hr

end TongWorld.ArithmeticCuts
