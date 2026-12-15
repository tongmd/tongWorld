import TongWorld.CutIntegral

/-! # Splitting a modulus between two neighboring residues -/

namespace TongWorld.ArithmeticCuts

/-- Each prime power in a divisor of the lcm can be assigned entirely
to one of the two arguments. This also covers a zero argument. -/
theorem coprime_factors_of_dvd_lcm {m x y : ℕ} (h : m ∣ Nat.lcm x y) :
    ∃ p q : ℕ, p*q = m ∧ Nat.Coprime p q ∧ p ∣ x ∧ q ∣ y := by
  by_cases hx : x = 0
  · exact ⟨m,1,mul_one _,Nat.coprime_one_right _,hx.symm ▸ dvd_zero _,one_dvd _⟩
  by_cases hy : y = 0
  · exact ⟨1,m,one_mul _,Nat.coprime_one_left _,one_dvd _,hy.symm ▸ dvd_zero _⟩
  rw [← Nat.factorizationLCMLeft_mul_factorizationLCMRight hx hy] at h
  obtain ⟨p,q,hp,hq,hpq⟩ := exists_dvd_and_dvd_of_dvd_mul h
  exact ⟨p,q,hpq.symm,Nat.Coprime.of_dvd hp hq
      (Nat.coprime_factorizationLCMLeft_factorizationLCMRight x y),
    hp.trans (Nat.factorizationLCMLeft_dvd_left x y),
    hq.trans (Nat.factorizationLCMRight_dvd_right x y)⟩

/-- The factors assigned to d−1 and d+1 are each coprime to d. -/
theorem neighbor_factors {m d : ℕ} (hm : 2 ≤ m) (hd : 0 < d)
    (h : m ∣ Nat.lcm (d-1) (d+1)) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p*q = m ∧ Nat.Coprime p q ∧
      Nat.Coprime p d ∧ Nat.Coprime q d ∧ p ∣ d-1 ∧ q ∣ d+1 := by
  obtain ⟨p,q,hpq,hcop,hp,hq⟩ := coprime_factors_of_dvd_lcm h
  have hm' : 0 < m := by omega
  have hp' : 0 < p := Nat.pos_of_dvd_of_pos (hpq ▸ dvd_mul_right p q) hm'
  have hq' : 0 < q := Nat.pos_of_dvd_of_pos (hpq ▸ dvd_mul_left q p) hm'
  exact ⟨p,q,hp',hq',hpq,hcop,
    Nat.Coprime.of_dvd_left hp ((Nat.coprime_self_sub_left hd).mpr (Nat.coprime_one_left d)),
    Nat.Coprime.of_dvd_left hq (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left d)),hp,hq⟩

end TongWorld.ArithmeticCuts
