import TongWorld.BinaryUpper

/-! # Rounding to either signed binary residue -/

namespace TongWorld.ArithmeticCuts

/-- First positive denominator at the two-unit energy threshold in
the classes 2 or −2 modulo m. -/
noncomputable def binaryBudget (m : ℕ) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ 2 ≤ (d:ℝ)^2*ε^2 ∧
    ((m:ℤ) ∣ (d:ℤ)-2 ∨ (m:ℤ) ∣ (d:ℤ)+2)}

variable {m d : ℕ} {ε : ℝ}

theorem binary_signed_coprime (hc : Nat.Coprime 2 m)
    (hmod : (m:ℤ) ∣ (d:ℤ)-2 ∨ (m:ℤ) ∣ (d:ℤ)+2) : Nat.Coprime d m := by
  by_contra h
  obtain ⟨p,hp,hpd,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpd' := Int.natCast_dvd_natCast.mpr hpd
  have hpm' := Int.natCast_dvd_natCast.mpr hpm
  have hp2 : (p:ℤ) ∣ 2 := by
    rcases hmod with hx|hx
    · simpa using dvd_sub hpd' (hpm'.trans hx)
    · simpa using dvd_sub (hpm'.trans hx) hpd'
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,by exact_mod_cast hp2,hpm⟩ hc

theorem binary_scale_iff (he : 0 < ε) :
    2 ≤ (d:ℝ)^2*ε^2 ↔ Real.sqrt 2 / ε ≤ d := by
  rw [div_le_iff₀ he,Real.sqrt_le_iff,mul_pow,and_iff_right (by positivity : 0 ≤ (d:ℝ)*ε)]

private theorem binary_witness (hm : 2 ≤ m) (he : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ 2 ≤ (d:ℝ)^2*ε^2 ∧ (m:ℤ) ∣ (d:ℤ)-2 ∧
      (d:ℝ) < Real.sqrt 2 / ε + m := by
  let u := Real.sqrt 2 / ε
  have hu : 0 < u := by unfold u; positivity
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith only [hm']
  let k := ⌈(u-2)/m⌉₊
  let d := k*m+2
  have hd : (d:ℝ) = (k:ℝ)*m+2 := by simp [d]
  refine ⟨d,by unfold d; omega,(binary_scale_iff he).mpr ?_,⟨k,by simp [d,mul_comm]⟩,?_⟩
  · rw [hd]
    exact sub_le_iff_le_add.mp ((div_le_iff₀ hp).mp (Nat.le_ceil _))
  change (d:ℝ) < u + m
  rw [hd]
  by_cases hc : 0 ≤ (u-2)/m
  · have hk := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hc) hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hk
    unfold k
    linarith only [hk]
  · have hk : k = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hc)
    rw [hk,Nat.cast_zero,zero_mul]
    linarith only [hm',hu]

theorem binaryBudget_spec (hm : 2 ≤ m) (he : 0 < ε) :
    let d := binaryBudget m ε
    0 < d ∧ 2 ≤ (d:ℝ)^2*ε^2 ∧ ((m:ℤ) ∣ (d:ℤ)-2 ∨ (m:ℤ) ∣ (d:ℤ)+2) := by
  obtain ⟨d,hd,herr,hmod,_⟩ := binary_witness hm he
  let S := {k : ℕ | 0 < k ∧ 2 ≤ (k:ℝ)^2*ε^2 ∧
    ((m:ℤ) ∣ (k:ℤ)-2 ∨ (m:ℤ) ∣ (k:ℤ)+2)}
  exact Nat.sInf_mem (s := S) ⟨d,hd,herr,Or.inl hmod⟩

theorem binaryBudget_window (hm : 2 ≤ m) (he : 0 < ε) :
    Real.sqrt 2 ≤ ε*(binaryBudget m ε:ℝ) ∧
      ε*(binaryBudget m ε:ℝ) < Real.sqrt 2 + ε*m := by
  obtain ⟨d,hd,herr,hmod,hlt⟩ := binary_witness hm he
  have hle : binaryBudget m ε ≤ d := Nat.sInf_le ⟨hd,herr,Or.inl hmod⟩
  have hx := mul_lt_mul_of_pos_left ((Nat.cast_le.mpr hle).trans_lt hlt) he
  rw [mul_add,mul_div_cancel₀ _ he.ne'] at hx
  exact ⟨(div_le_iff₀' he).mp ((binary_scale_iff he).mp (binaryBudget_spec hm he).2.1),hx⟩

theorem binary_minimum_le (hm : 2 ≤ m) (he : 0 < ε) (r : Bool)
    (hc : r = true → Nat.Coprime 2 m) : cyclicMinimum 2 m ε r ≤ binaryBudget m ε := by
  obtain ⟨hd,herr,hmod⟩ := binaryBudget_spec hm he
  exact cyclic_minimum_le (binary_signed_upper hm hd hmod herr)
    (fun hr => binary_signed_coprime (hc hr) hmod)

theorem binary_small_window (hm : 2 ≤ m) (he : 0 < ε) (hsmall : ε*(m:ℝ) ≤ 1/8)
    (hd : d ≤ binaryBudget m ε) : ε ≤ 1/12 ∧ 4*(d:ℝ)^2*ε^2 < 11 := by
  have hε := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ m by exact_mod_cast hm) he.le
  have hroot : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have hu := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) he.le).trans_lt
    (binaryBudget_window hm he).2
  have hs : ε*(d:ℝ) ≤ 13/8 := by linarith only [hu,hroot,hsmall]
  refine ⟨by linarith only [hε,hsmall],?_⟩
  linarith only [pow_le_pow_left₀ (by positivity) hs 2]

end TongWorld.ArithmeticCuts
