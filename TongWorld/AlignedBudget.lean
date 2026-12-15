import TongWorld.RoundParity

/-! # Denominator budgets at a multiple of the correction modulus -/

namespace TongWorld.ArithmeticCuts

private theorem aligned_energy_eq {s N u : ℕ} (hn : 0 < N) :
    (Real.sqrt ((s:ℝ)/N) / u)^2 * N = (s:ℝ)/u^2 := by
  rw [div_pow,Real.sq_sqrt (by positivity),div_right_comm,div_mul_cancel₀ _ (by positivity)]

/-- At a positive multiple of m, excluding residue zero increases the
least feasible denominator by exactly one. -/
theorem aligned_budget {s N m u : ℕ} (hs : 0 < s) (hn : 0 < N) (hm : 2 ≤ m)
    (hu : 0 < u) (hdv : m ∣ u) :
    let ε := Real.sqrt ((s:ℝ)/N) / u
    roundedBudget m s N ε true = u ∧ roundedBudget m s N ε false = u+1 := by
  let ε := Real.sqrt ((s:ℝ)/N) / u
  have he : 0 < ε := by unfold ε; positivity
  have hE : ε^2*N = (s:ℝ)/u^2 := aligned_energy_eq hn
  have hlo (a : Bool) : u ≤ roundedBudget m s N ε a := by
    obtain ⟨hd,h,_⟩ := roundedBudget_spec hm hs hn he a
    rw [hE] at h
    by_contra! hlt
    apply not_lt_of_ge h
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (Nat.cast_lt.mpr hlt)
        (by positivity) (by decide)) (by positivity))
  have hdv' : (m:ℤ) ∣ (u:ℤ) := Int.natCast_dvd_natCast.mpr hdv
  refine ⟨le_antisymm ?_ (hlo true),le_antisymm ?_ ?_⟩
  · unfold roundedBudget
    apply Nat.sInf_le
    exact ⟨hu,hE.symm.le,Or.inr (Or.inr ⟨rfl,hdv⟩)⟩
  · unfold roundedBudget
    apply Nat.sInf_le
    refine ⟨Nat.succ_pos u,?_,Or.inl ?_⟩
    · rw [hE]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_succ u)) 2)
    · simpa using hdv'
  · apply Nat.succ_le_of_lt
    refine lt_of_le_of_ne (hlo false) fun h => ?_
    have hres := (roundedBudget_spec hm hs hn he false).2.2
    rw [← h] at hres
    have h1 : (m:ℤ) ∣ 1 := by
      rcases hres with hminus|hplus|⟨hfalse,_⟩
      · simpa using dvd_sub hdv' hminus
      · simpa using dvd_sub hplus hdv'
      · contradiction
    have hle := Nat.le_of_dvd Nat.one_pos (show m ∣ 1 by exact_mod_cast h1)
    omega

/-- All denominators up to the integral threshold have cleared energy
strictly below the next integer. -/
theorem aligned_small_energy {s N u d : ℕ} (hs : 0 < s) (hn : 0 < N)
    (hu : 0 < u) (hd : d < u+1) :
    (d:ℝ)^2 * ((Real.sqrt ((s:ℝ)/N) / u)^2 * N) < s+1 := by
  have hd' : (d:ℝ) ≤ u := Nat.cast_le.mpr (Nat.le_of_lt_succ hd)
  rw [aligned_energy_eq hn]
  calc
    (d:ℝ)^2 * ((s:ℝ)/u^2) ≤ (u:ℝ)^2 * ((s:ℝ)/u^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd' 2)
        (div_nonneg (Nat.cast_pos.mpr hs).le (sq_nonneg _))
    _ = s := by rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
    _ < (s:ℝ)+1 := lt_add_one _

end TongWorld.ArithmeticCuts
