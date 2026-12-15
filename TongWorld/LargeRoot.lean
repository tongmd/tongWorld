import TongWorld.PowerResidue

/-! # Unbounded least absolute representatives of square roots of minus one -/

namespace TongWorld.ArithmeticCuts

/-- A prime divisor of ((M² + 5)!)² + 1 exceeds M² + 5. Reducing the
factorial to its least absolute residue preserves the square modulo p,
so the residue itself must exceed M. -/
theorem large_negative_root (M : ℕ) :
    ∃ p d : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ 0 < d ∧ 2*d ≤ p ∧ M < d ∧
      (p:ℤ) ∣ (d:ℤ)^2+1 ∧ residueDistance d p = d := by
  let f := (M^2 + 5).factorial
  have hf : 0 < f := Nat.factorial_pos _
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (show f^2 + 1 ≠ 1 by
    have := pow_pos hf 2
    omega)
  have hlarge : M^2 + 5 < p := by
    by_contra! hle
    have hpf : p ∣ f := Nat.dvd_factorial hp.pos hle
    have hsq : p ∣ f^2 := dvd_pow hpf (by decide : 2 ≠ 0)
    exact hp.not_dvd_one ((Nat.dvd_add_right hsq).mp hdiv)
  let d := residueDistance f p
  have hhalf : 2*d ≤ p := by
    have := Nat.mod_lt f hp.pos
    unfold d residueDistance
    omega
  obtain ⟨c,hc,_,he⟩ := nearest_multiple f hp.pos
  have hroot : (p:ℤ) ∣ (d:ℤ)^2+1 := by
    unfold d
    rw [← he, Int.natCast_natAbs, sq_abs]
    have heq : ((f:ℤ)-c)^2+1 = (f:ℤ)^2+1 + (c:ℤ)*(c-2*(f:ℤ)) := by ring
    rw [heq]
    exact dvd_add (by exact_mod_cast hdiv) (dvd_mul_of_dvd_left (by exact_mod_cast hc) _)
  have hle : p ≤ d^2+1 := Nat.le_of_dvd (by positivity) (by exact_mod_cast hroot)
  have hM : M < d := by
    apply lt_of_not_ge
    intro hmd
    have := Nat.pow_le_pow_left hmd 2
    omega
  refine ⟨p,d,hp,by omega,by omega,hhalf,hM,hroot,?_⟩
  rw [residueDistance, Nat.mod_eq_of_lt (by omega : d < p), min_eq_left (by omega)]

end TongWorld.ArithmeticCuts
