import TongWorld.MatrixRounding
import TongWorld.TensorRounding

/-! # Rounding at every positive tolerance for small moduli

For 2 and 3, every residue is zero or a signed unit. For 2, 3, 4 and
6, every unit is a signed unit. In these cases no precision hypothesis
is needed to pass from the integral energy bound to the exact minimum.
-/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {m s N R d : ℕ} {ε : ℝ}

private theorem small_residue (hm : m = 2 ∨ m = 3) (d : ℕ) :
    ((m:ℤ) ∣ (d:ℤ) - 1 ∨ (m:ℤ) ∣ (d:ℤ) + 1) ∨ m ∣ d := by
  rcases hm with rfl | rfl <;> norm_num <;> omega

theorem small_coprime_signed (hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6)
    (hc : Nat.Coprime d m) : (m:ℤ) ∣ (d:ℤ) - 1 ∨ (m:ℤ) ∣ (d:ℤ) + 1 := by
  have hn (p : ℕ) (hp : 2 ≤ p) (hpm : p ∣ m) : ¬ p ∣ d := by
    intro hpd
    have := Nat.eq_one_of_dvd_coprimes hc hpd hpm
    omega
  rcases hm with rfl | rfl | rfl | rfl
  · have := hn 2 le_rfl (by decide)
    norm_num
    omega
  · have := hn 3 (by decide) (by decide)
    norm_num
    omega
  · have := hn 2 le_rfl (by decide)
    norm_num
    omega
  · have h₂ := hn 2 le_rfl (by decide)
    have h₃ := hn 3 (by decide) (by decide)
    have h := Nat.mod_add_div d 6
    have hr : d % 6 < 6 := Nat.mod_lt _ (by decide)
    norm_num
    interval_cases d % 6 <;> omega

private theorem energy_iff_scale (hs : 0 < s) (hn : 0 < N) (he : 0 < ε) :
    (0 < d ∧ (s:ℝ)/(d:ℝ)^2 ≤ ε^2*N) ↔ Real.sqrt ((s:ℝ)/N) / ε ≤ d := by
  by_cases hd : 0 < d
  · rw [and_iff_right hd, div_le_iff₀ (by positivity), div_le_iff₀ he,
      Real.sqrt_le_iff, and_iff_right (by positivity), div_le_iff₀ (by positivity)]
    ring_nf
  · have hd' : d = 0 := by omega
    have hu : 0 < Real.sqrt ((s:ℝ)/N) / ε := by positivity
    simp only [hd', lt_self_iff_false, false_and, Nat.cast_zero, false_iff]
    exact not_le_of_gt hu

/-- The first integer at least the scale that is coprime to the modulus. -/
theorem roundedBudget_first_coprime (hs : 0 < s) (hn : 0 < N)
    (hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) (he : 0 < ε) :
    IsLeast {d : ℕ | Real.sqrt ((s:ℝ)/N) / ε ≤ d ∧ Nat.Coprime d m}
      (roundedBudget m s N ε false) := by
  constructor
  · obtain ⟨hd,herr,hres⟩ := roundedBudget_spec (m := m) (by omega) hs hn he false
    exact ⟨(energy_iff_scale hs hn he).mp ⟨hd,herr⟩, signed_coprime (by simpa using hres)⟩
  · rintro d ⟨hu,hc⟩
    obtain ⟨hd,herr⟩ := (energy_iff_scale hs hn he).mpr hu
    unfold roundedBudget
    apply Nat.sInf_le
    exact ⟨hd,herr,(small_coprime_signed hm hc).imp_right Or.inl⟩

private theorem feasible_scale (hs : 0 < s) (hm : 2 ≤ m) (he : 0 < ε)
    (hf : CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R d ε) :
    Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε ≤ d := by
  have h := identity_integral_lower hm hf
  rw [Fintype.card_fin, Nat.cast_add, add_sub_cancel_right] at h
  exact (energy_iff_scale hs (by omega) he).mp ⟨hf.1, by simpa only [Nat.cast_add] using h⟩

/-- With no coprimality constraint, the two smallest moduli allow every
integer at or above the energy threshold. -/
theorem identity_small_unrestricted (hs : 0 < s) (hr : s ≤ R) (hm : m = 2 ∨ m = 3)
    (he : 0 < ε) :
    identityMinimum (s+R) m R ε false = ⌈Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε⌉₊ := by
  unfold identityMinimum cutMinimum
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨hd,herr⟩ := (energy_iff_scale hs (N := s+R) (by omega) he).mpr (Nat.le_ceil _)
    refine ⟨?_, by simp⟩
    rcases small_residue hm ⌈Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε⌉₊ with hsign | hzero
    · exact identity_signed_upper hs hr (by omega) hd hsign herr
    · exact identity_zero_upper hr hd hzero herr
  · rintro d ⟨hf,_⟩
    exact Nat.ceil_le.mpr (feasible_scale hs (by omega) he hf)

/-- For each of these moduli, the coprime minimum of the identity is
the first coprime denominator meeting the energy constraint. -/
theorem identity_small_coprime (hs : 0 < s) (hr : s ≤ R)
    (hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) (he : 0 < ε) :
    identityMinimum (s+R) m R ε true = roundedBudget m s (s+R) ε false := by
  have hmin := roundedBudget_first_coprime hs (N := s+R) (by omega) hm he
  unfold identityMinimum cutMinimum
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨hd,herr⟩ := (energy_iff_scale hs (by omega) he).mpr hmin.1.1
    exact ⟨identity_signed_upper hs hr (by omega) hd (small_coprime_signed hm hmin.1.2) herr,
      fun _ => hmin.1.2⟩
  · rintro d ⟨hf,hc⟩
    exact hmin.2 ⟨feasible_scale hs (by omega) he hf, hc rfl⟩

/-- A single separating cut suffices for the coprime conclusion at
every positive tolerance. -/
theorem tensor_small_coprime {V I : Type*} {A : V → Type*}
    [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    (e : I ↪ Entries A) (C : V → Prop) (hc : Separates e C)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R)
    (hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R) (he : 0 < ε) :
    tensorMinimum (supportTensor e) P m ε true =
      roundedBudget m s (Fintype.card I) ε false := by
  exact tensor_rounding_of_residues e C hc hn hs hr (by omega) P hp hz he true
    (fun _ _ _ hcop => small_coprime_signed hm (hcop rfl))

end TongWorld.ArithmeticCuts
