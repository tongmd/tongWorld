import TongWorld.PowerLevel
import TongWorld.PowerUpper
import TongWorld.PowerPure

/-! # Which monic divisors occur, and which can be powers of the linear factor? -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {p a b L R s : ℕ}

theorem ram_degree_iff (hp : p.Prime) (hb : 0 < b) :
    (∃ Q : Polynomial (ZMod (p^b)), Q.Monic ∧ Q.natDegree = R ∧
      Q ∣ X^(p^a) - 1) ↔ ramCap p a b R = R := by
  have hm : 2 ≤ p^b := Nat.one_lt_pow hb.ne' hp.one_lt
  letI : Fact (1 < p^b) := ⟨hm⟩
  rw [← ram_factor_iff hp hb]
  constructor
  · rintro ⟨Q,hQ,dQ,P,he⟩
    have hP : P.Monic := hQ.of_mul_monic_left (by
      rw [← he]
      simpa using monic_X_pow_sub_C (1 : ZMod (p^b)) (pow_pos hp.pos a).ne')
    have hd : R + P.natDegree = p^a := by
      rw [← dQ,← hQ.natDegree_mul hP,← he]
      simpa using (natDegree_X_pow_sub_C (n := p^a) (r := (1 : ZMod (p^b))))
    exact ⟨P,Q,hP,by omega,hQ,dQ,(mul_comm _ _).trans he.symm⟩
  · rintro ⟨P,Q,_,_,hQ,dQ,he⟩
    exact ⟨Q,hQ,dQ,P,he.symm.trans (mul_comm _ _)⟩

/-- Both budgets can be met by one exact product. The original pair need
not split into a factorization by cancellation. -/
theorem ram_pad_iff (hp : p.Prime) (hb : 0 < b) :
    WindowCover (p^a) (p^b) L R ↔
    ∃ P Q : Polynomial (ZMod (p^b)), P.Monic ∧ P.natDegree ≤ L ∧
      Q.Monic ∧ Q.natDegree ≤ R ∧ P*Q = X^(p^a) - 1 := by
  have hm : 2 ≤ p^b := Nat.one_lt_pow hb.ne' hp.one_lt
  constructor
  · intro hw
    have h := (ram_cover_iff hp hb).mp hw
    have hc := ramCap_le (a := a) (b := b) (R := R) hp
    have hw' : WindowCover (p^a) (p^b) (p^a-ramCap p a b R) (ramCap p a b R) := by
      obtain ⟨A,B,hA,dA,hB,dB,he⟩ := ram_exact (a := a) (R := R) hp hb
      exact power_cover_of_int hm A B hA dA.le hB dB.le (by rwa [Nat.cast_pow])
    obtain ⟨P,Q,hP,dP,hQ,dQ,he⟩ := window_cover_eq hm (pow_pos hp.pos _) (by omega) hw'
    exact ⟨P,Q,hP,by omega,hQ,by omega,he⟩
  · rintro ⟨P,Q,hP,dP,hQ,dQ,he⟩
    exact window_pad_dvd hm P Q hP dP hQ dQ he.symm.dvd

theorem ram_linear_iff (hp : p.Prime) :
    (X - 1 : Polynomial (ZMod (p^(b+1))))^s ∣ X^(p^(a+b)) - 1 ↔ s ≤ p^a := by
  rw [low_coeff_dvd_iff]
  refine ⟨fun h => le_of_not_gt fun hs => ?_,fun h i hi his =>
    power_coeff_low_general hp hi (his.trans_le h)⟩
  exact (power_coeff_edge_general hp).2 (h _ (pow_pos hp.pos _) hs)

end TongWorld.ArithmeticCuts
