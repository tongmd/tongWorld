import TongWorld.TensorAsymptotics

/-! # Rounding the denominator at the integral energy threshold -/

noncomputable section
namespace TongWorld.ArithmeticCuts

/-- First denominator meeting the energy constraint in the residue classes
±1 modulo m, with zero included exactly when allowed. -/
def roundedBudget (m s N : ℕ) (ε : ℝ) (allowZero : Bool) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ (s:ℝ)/(d:ℝ)^2 ≤ ε^2*N ∧
    ((m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1 ∨ (allowZero = true ∧ m ∣ d))}

variable {m s N : ℕ} {ε : ℝ}

private theorem round_energy (hn : 0 < N) (he : 0 < ε) :
    (Real.sqrt ((s:ℝ)/N) / ε)^2 * (ε^2*N) = s := by
  rw [div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  exact Or.inl (mul_comm _ _)

variable (hm : 2 ≤ m) (hs : 0 < s) (hn : 0 < N) (he : 0 < ε)
include hm hs hn he

private theorem round_witness :
    ∃ d : ℕ, 0 < d ∧ (s:ℝ)/(d:ℝ)^2 ≤ ε^2*N ∧ (m:ℤ) ∣ (d:ℤ)-1 ∧
      (d:ℝ) < Real.sqrt ((s:ℝ)/N) / ε + m := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  have hu : 0 < u := by unfold u; positivity
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  let k := ⌈(u-1)/m⌉₊
  let d := k*m+1
  have hd : 0 < d := Nat.succ_pos _
  have hd' : (d:ℝ) = (k:ℝ)*m+1 := by simp [d]
  have hud : u ≤ (d:ℝ) := by
    rw [hd']
    exact sub_le_iff_le_add.mp ((div_le_iff₀ hm0).mp (Nat.le_ceil _))
  refine ⟨d,hd,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (round_energy (s := s) hn he).symm.le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hud 2) (by positivity))
  · exact ⟨k,by simp [d,mul_comm]⟩
  · change (d:ℝ) < u + m
    rw [hd']
    by_cases h : 0 ≤ (u-1)/m
    · have hk := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one h) hm0
      rw [add_mul,div_mul_cancel₀ _ hm0.ne'] at hk
      unfold k
      linarith only [hk]
    · have hk : k = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge h)
      rw [hk,Nat.cast_zero,zero_mul]
      linarith only [hu,hm']

theorem roundedBudget_spec (allowZero : Bool) :
    let d := roundedBudget m s N ε allowZero
    0 < d ∧ (s:ℝ)/(d:ℝ)^2 ≤ ε^2*N ∧
      ((m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1 ∨ (allowZero = true ∧ m ∣ d)) := by
  obtain ⟨d,hd,herr,hmod,_⟩ := round_witness hm hs hn he
  let S := {d : ℕ | 0 < d ∧ (s:ℝ)/(d:ℝ)^2 ≤ ε^2*N ∧
    ((m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1 ∨ (allowZero = true ∧ m ∣ d))}
  have hS : S.Nonempty := ⟨d,hd,herr,Or.inl hmod⟩
  exact Nat.sInf_mem hS

theorem roundedBudget_lt (allowZero : Bool) :
    (roundedBudget m s N ε allowZero : ℝ) < Real.sqrt ((s:ℝ)/N) / ε + m := by
  obtain ⟨d,hd,herr,hmod,hlt⟩ := round_witness hm hs hn he
  refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) hlt
  unfold roundedBudget
  apply Nat.sInf_le
  exact ⟨hd,herr,Or.inl hmod⟩

/-- Below the rounded threshold, integrality leaves no room for one more
unit of squared residual after clearing denominators. -/
theorem below_rounded_energy {allowZero : Bool} {d : ℕ}
    (hu : (2*(s:ℝ)+1)*m ≤ Real.sqrt ((s:ℝ)/N) / ε)
    (hd : d < roundedBudget m s N ε allowZero) :
    (d:ℝ)^2 * (ε^2*N) < s+1 := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  have hu0 : 0 < u := by unfold u; positivity
  have hs0 : (0:ℝ) < s := by positivity
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hsm : (s:ℝ)*m ≤ u := by
    exact (mul_le_mul_of_nonneg_right (by linarith : (s:ℝ) ≤ 2*s+1) hm0).trans hu
  have hdu : (d:ℝ) < u + m :=
    (Nat.cast_lt.mpr hd).trans (roundedBudget_lt hm hs hn he allowZero)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg u)
  calc
    (d:ℝ)^2 * (ε^2*N) * u^2 = (d:ℝ)^2 * s := by
      rw [mul_assoc,mul_comm (ε^2*N),show u^2 * (ε^2*N) = s from round_energy hn he]
    _ < (u + m)^2 * s :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdu (by positivity) (by decide)) hs0
    _ ≤ (s+1) * u^2 := by
      change (2*(s:ℝ)+1)*m ≤ u at hu
      nlinarith only [mul_le_mul_of_nonneg_right hu hu0.le, mul_le_mul_of_nonneg_right hsm hm0]

end TongWorld.ArithmeticCuts
end
