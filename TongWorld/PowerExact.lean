import TongWorld.PowerDigits
import TongWorld.PowerLayer
import TongWorld.PowerAttach

/-! # Realizing the degree allocation by an exact factorization modulo a prime power -/

namespace TongWorld.ArithmeticCuts
open Polynomial

private theorem ram_exact_attach {p a b : ℕ} (hp : p.Prime) (hb : 0 < b)
    {A B : ℤ[X]} (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree + B.natDegree = p^a)
    (he : C ((p : ℤ)^b) ∣ A*B - ramPeriod (p^a))
    (eA : A.map (Int.castRingHom (ZMod p)) = X^A.natDegree)
    (eB : B.map (Int.castRingHom (ZMod p)) = X^B.natDegree) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = p^(a+1) - p^a + A.natDegree ∧
      C ((p : ℤ)^(b+1)) ∣ P*B - ramPeriod (p^(a+1)) ∧
      P.map (Int.castRingHom (ZMod p)) = X^P.natDegree := by
  have h₂ : p^a + p^a ≤ p^(a+1) := by
    rw [pow_succ, ← Nat.mul_two]
    exact Nat.mul_le_mul_left _ hp.two_le
  have h₀ := pow_pos hp.pos a
  obtain ⟨P, hP, dP, he', eP⟩ := power_attach_map hb A B (ramPeriod (p^a)) (ramLayer p a)
    hA hB (ramLayer_monic hp a) (ramLayer_natDegree hp a) (by omega)
    ((ramPeriod_natDegree h₀).trans hd.symm) (ramPeriod_monic h₀) he eB (ramLayer_map hp a)
  refine ⟨P, hP, dP, ?_, ?_⟩
  · rwa [ramPeriod_step]
  · rw [eP, eA, dP, ← pow_add]

/-- Maintain the monomial reductions on both sides so that either factor
may receive the next layer. -/
private theorem ram_exact_map {p a b R : ℕ} (hp : p.Prime) (hb : 0 < b) :
    ∃ A B : ℤ[X], A.Monic ∧ A.natDegree = p^a - ramCap p a b R ∧
      B.Monic ∧ B.natDegree = ramCap p a b R ∧
      C ((p : ℤ)^b) ∣ A*B - ramPeriod (p^a) ∧
      A.map (Int.castRingHom (ZMod p)) = X^A.natDegree ∧
      B.map (Int.castRingHom (ZMod p)) = X^B.natDegree := by
  induction a generalizing b R with
  | zero =>
    have hc := (ramCap_le (a := 0) (b := b) (R := R) hp).2
    refine ⟨_, _, monic_X_pow _, natDegree_X_pow _, monic_X_pow _, natDegree_X_pow _, ?_, ?_, ?_⟩
    · rw [← pow_add, Nat.sub_add_cancel hc]
      simp [ramPeriod]
    · rw [Polynomial.map_pow, map_X, natDegree_X_pow]
    · rw [Polynomial.map_pow, map_X, natDegree_X_pow]
  | succ a ih =>
    match b with
    | 0 => exact False.elim (by omega)
    | 1 =>
      have hc := (ramCap_le (a := a+1) (b := 1) (R := R) hp).2
      refine ⟨_, _, monic_X_pow _, natDegree_X_pow _, monic_X_pow _, natDegree_X_pow _, ?_, ?_, ?_⟩
      · rw [pow_one, ← pow_add, Nat.sub_add_cancel hc]
        apply seed_difference (m := p)
        rw [Polynomial.map_pow, map_X, ramPeriod_map hp]
      · rw [Polynomial.map_pow, map_X, natDegree_X_pow]
      · rw [Polynomial.map_pow, map_X, natDegree_X_pow]
    | b+2 =>
      have hle : p^a ≤ p^(a+1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ _)
      by_cases h : p^(a+1) - p^a ≤ R
      · simp only [ramCap, if_pos h]
        obtain ⟨A, B, hA, dA, hB, dB, he, eA, eB⟩ :=
          ih (R := R - (p^(a+1) - p^a)) (b := b+1) (Nat.succ_pos _)
        have hc := (ramCap_le (a := a) (b := b+1) (R := R - (p^(a+1) - p^a)) hp).2
        rw [mul_comm A B] at he
        obtain ⟨P, hP, dP, he', eP⟩ := ram_exact_attach hp (Nat.succ_pos _) hB hA
          (by omega : B.natDegree + A.natDegree = p^a) he eB eA
        rw [mul_comm P A] at he'
        exact ⟨A, P, hA, by omega, hP, by omega, he', eA, eP⟩
      · simp only [ramCap, if_neg h]
        obtain ⟨A, B, hA, dA, hB, dB, he, eA, eB⟩ :=
          ih (R := R) (b := b+1) (Nat.succ_pos _)
        have hc := (ramCap_le (a := a) (b := b+1) (R := R) hp).2
        obtain ⟨P, hP, dP, he', eP⟩ := ram_exact_attach hp (Nat.succ_pos _) hA hB
          (by omega : A.natDegree + B.natDegree = p^a) he eA eB
        exact ⟨P, B, hP, by omega, hB, dB, he', eP, eB⟩

theorem ram_exact {p a b R : ℕ} (hp : p.Prime) (hb : 0 < b) :
    ∃ A B : ℤ[X], A.Monic ∧ A.natDegree = p^a - ramCap p a b R ∧
      B.Monic ∧ B.natDegree = ramCap p a b R ∧ C ((p : ℤ)^b) ∣ A*B - ramPeriod (p^a) := by
  obtain ⟨A, B, hA, dA, hB, dB, he, _⟩ := ram_exact_map (a := a) (R := R) hp hb
  exact ⟨A, B, hA, dA, hB, dB, he⟩

end TongWorld.ArithmeticCuts
