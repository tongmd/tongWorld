import TongWorld.RoundBudget

/-! # The first gap in the signed denominator budget -/

namespace TongWorld.ArithmeticCuts

/-- Tolerance at which the denominator m−2 admits four units of grid
energy per missing dimension. -/
noncomputable def halfEndpoint (s N m : ℕ) : ℝ :=
  Real.sqrt ((s:ℝ)/N) / (((m:ℝ)-2)/2)

theorem half_endpoint {s N m : ℕ} (hs : 0 < s) (hn : 0 < N) (hm : 5 ≤ m) (ho : Odd m) :
    let ε := halfEndpoint s N m
    0 < ε ∧ Real.sqrt ((s:ℝ)/N)/ε = ((m:ℝ)-2)/2 ∧
      roundedBudget m s N ε false = m-1 ∧ Nat.Coprime m (m-2) ∧
      ((m-2:ℕ):ℝ)^2 * (ε^2*N) = 4*s ∧
      ∀ d : ℕ, d < m-2 → (d:ℝ)^2 * (ε^2*N) < 4*s := by
  let ε := halfEndpoint s N m
  let u := ((m:ℝ)-2)/2
  have hm' : (5:ℝ) ≤ m := by exact_mod_cast hm
  have hu : 1 < u := by unfold u; linarith only [hm']
  have hu0 : 0 < u := by linarith only [hu]
  have hroot : 0 < Real.sqrt ((s:ℝ)/N) := by positivity
  have he : 0 < ε := div_pos hroot hu0
  have hE : ε^2*N = (s:ℝ)/u^2 := by
    change (Real.sqrt ((s:ℝ)/N) / u)^2 * N = _
    rw [div_pow,Real.sq_sqrt (by positivity),div_right_comm,div_mul_cancel₀ _ (by positivity)]
  have hcost : ((m-2:ℕ):ℝ)^2 * (ε^2*N) = 4*s := by
    have hcast : ((m-2:ℕ):ℝ) = 2*u := by
      rw [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat]
      unfold u
      ring
    rw [hcast,hE,mul_pow,mul_assoc,mul_div_cancel₀ _ (by positivity)]
    norm_num
  refine ⟨he,?_,?_,?_,hcost,?_⟩
  · change Real.sqrt ((s:ℝ)/N) / ε = u
    apply (div_eq_iff he.ne').mpr
    exact (mul_div_cancel₀ _ hu0.ne').symm
  · change roundedBudget m s N ε false = m-1
    apply le_antisymm
    · have hk : 0 < m-1 := by omega
      have hk' : u ≤ ((m-1:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
        unfold u
        linarith only [hm']
      unfold roundedBudget
      apply Nat.sInf_le
      refine ⟨hk,?_,Or.inr (Or.inl ?_)⟩
      · rw [hE]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hu0.le hk' 2)
      · rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,sub_add_cancel]
    · let a := roundedBudget m s N ε false
      obtain ⟨ha,haE,haR⟩ := roundedBudget_spec (by omega : 2 ≤ m) hs hn he false
      change (s:ℝ)/(a:ℝ)^2 ≤ ε^2*N at haE
      rw [hE] at haE
      have ha' : 1 < a := by
        by_contra! hh
        have hau : (a:ℝ) < u := lt_of_le_of_lt (by exact_mod_cast hh) hu
        apply (not_lt_of_ge haE)
        exact div_lt_div_of_pos_left (by positivity) (by positivity)
          (pow_lt_pow_left₀ hau (by positivity) (by decide))
      change m-1 ≤ a
      change (m:ℤ) ∣ (a:ℤ)-1 ∨ (m:ℤ) ∣ (a:ℤ)+1 ∨ (false = true ∧ m ∣ a) at haR
      rcases haR with hp|hp|⟨hfalse,_⟩
      · have := Int.le_of_dvd (by omega) hp
        omega
      · have := Int.le_of_dvd (by omega) hp
        omega
      · contradiction
  · obtain ⟨k,hk⟩ := ho
    refine Nat.isCoprime_iff_coprime.mp ⟨1-(k:ℤ),k,?_⟩
    rw [Nat.cast_sub (by omega : 2 ≤ m),hk]
    push_cast
    ring
  · intro d hd
    rw [← hcost]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (Nat.cast_lt.mpr hd) (by positivity)
      (by decide)) (by positivity)

end TongWorld.ArithmeticCuts
