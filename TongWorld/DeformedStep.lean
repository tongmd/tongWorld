import TongWorld.PrescribeGCD
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Steps preserving prescribed common factors of the coordinate orders -/

namespace TongWorld.ArithmeticCuts

private theorem deformation_step {N m L P : ℕ} (hN : 0 < N)
    (hm : 2 ≤ m) (hL : 0 < L) (hP : Nat.Coprime P (m*L)) (hp : 0 < P) :
    ∃ h q : ℕ, m*P ∣ h ∧ (N = 1 → h = 0) ∧
      N+h = Nat.gcd N m*q ∧ Nat.Coprime q L := by
  by_cases hone : N = 1
  · subst N
    exact ⟨0,1,dvd_zero _,fun _ => rfl,by simp,by simp⟩
  obtain ⟨h,hh,hg⟩ := prescribe_gcd hN (dvd_mul_right (m*P) L) (by positivity)
  have hPL := Nat.Coprime.of_dvd_right (dvd_mul_left L m) hP
  have hg' : Nat.gcd (N+h) (m*L) = Nat.gcd N m := by
    have hd : m*L ∣ m*P*L := mul_dvd_mul (dvd_mul_right m P) (dvd_refl _)
    have hx := congrArg (fun a => Nat.gcd a (m*L)) hg
    dsimp only at hx
    rwa [Nat.gcd_assoc,Nat.gcd_eq_right hd,Nat.gcd_assoc,Nat.gcd_mul_left,
      hPL.gcd_eq_one,mul_one] at hx
  obtain ⟨q,hq⟩ : Nat.gcd N m ∣ N+h := hg' ▸ Nat.gcd_dvd_left _ _
  refine ⟨h,q,hh,fun he => (hone he).elim,hq,?_⟩
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_right N m
  have hmL : m*L = Nat.gcd N m*(u*L) := by rw [← mul_assoc,← hu]
  rw [hq,hmL,Nat.gcd_mul_left] at hg'
  have hc : Nat.Coprime q (u*L) :=
    Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left m hN) (hg'.trans (mul_one _).symm)
  exact Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hc

/-- Choose steps divisible by mP, fixing trivial coordinates and leaving
only the specified gcd factors in common with the period L. -/
theorem deformation_steps {J : Type*} [Fintype J] (n : J → ℕ) (hn : ∀ j, 0 < n j)
    {m L P : ℕ} (hm : 2 ≤ m) (hL : 0 < L) (hP : Nat.Coprime P (m*L)) (hp : 0 < P) :
    ∃ h : J → ℕ, (∀ j, m*P ∣ h j) ∧ (∀ j, n j = 1 → h j = 0) ∧
      ∃ q : ℕ, (∏ j, (n j+h j)) = (∏ j, Nat.gcd (n j) m)*q ∧ Nat.Coprime q L := by
  choose h q hh using fun j => deformation_step (hn j) hm hL hP hp
  refine ⟨h,fun j => (hh j).1,fun j => (hh j).2.1,∏ j, q j,?_,?_⟩
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (hh j).2.2.1
  · exact Nat.coprime_fintype_prod_left_iff.mpr fun j => (hh j).2.2.2

end TongWorld.ArithmeticCuts
