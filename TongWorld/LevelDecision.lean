import TongWorld.CapacityTest

/-! # A computable fixed-denominator capacity test -/

namespace TongWorld.ArithmeticCuts

private def levelEnergy {N : ℕ} (d : ℕ) (c : Fin N → ℕ) : ℕ :=
  ∑ i, ((d:ℤ) - c i).natAbs ^ 2

/-- Search the bounded coefficient vectors using only natural and integer
arithmetic. The last input is the integer budget for squared grid error. -/
def levelDecision (N R m d t : ℕ) : Bool :=
  let powers := (Finset.range (m*d+1)).filter (fun b => b ∣ m*d ∧ IsPrimePow b)
  decide (∃ c : Fin N → Fin (2*d+1),
    levelEnergy d (fun i => (c i).val) ≤ t ∧
    ∀ b ∈ powers, (Finset.univ.filter fun i => ¬ b ∣ (c i).val).card ≤ R)

private theorem level_energy_iff {N d t : ℕ} {ε : ℝ}
    (ht : t = ⌊(d:ℝ)^2*(ε^2*N)⌋₊) (c : Fin N → ℕ) :
    levelEnergy d c ≤ t ↔ (∑ i, ((d:ℝ)-c i)^2) ≤ (d:ℝ)^2*(ε^2*Fintype.card (Fin N)) := by
  rw [ht, Nat.le_floor_iff (by positivity), Fintype.card_fin]
  simp only [levelEnergy, Nat.cast_sum, Nat.cast_pow, Int.cast_natAbs,
    Int.cast_abs, Int.cast_sub, Int.cast_natCast, sq_abs]

/-- Flooring the real allowance is exact, since the error on the
denominator grid is an integer. Only divisors up to md need to be checked. -/
theorem level_decision {N R m d t : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hd : 0 < d) (ht : t = ⌊(d:ℝ)^2*(ε^2*N)⌋₊) :
    levelDecision N R m d t = true ↔ CapacityTest (Fin N) R m d ε := by
  simp only [levelDecision, decide_eq_true_eq]
  constructor
  · rintro ⟨c,hE,hcap⟩
    refine ⟨fun i => (c i).val,fun i => Nat.lt_succ_iff.mp (c i).isLt,?_,
      (level_energy_iff ht _).mp hE⟩
    intro b hp hb
    have hmd : 0 < m*d := Nat.mul_pos (by omega) hd
    have hmem : b ∈ Finset.range (m*d+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hmd hb))
    exact hcap b (Finset.mem_filter.mpr ⟨hmem,hb,hp⟩)
  · rintro ⟨c,hc,hcap,hE⟩
    refine ⟨fun i => ⟨c i,Nat.lt_succ_of_le (hc i)⟩,(level_energy_iff ht c).mpr hE,?_⟩
    intro b hb
    obtain ⟨_,hdiv,hp⟩ := Finset.mem_filter.mp hb
    exact hcap b hp hdiv

end TongWorld.ArithmeticCuts
