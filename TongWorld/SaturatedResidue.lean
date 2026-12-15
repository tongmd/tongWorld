import TongWorld.SaturatedMinor
import TongWorld.SaturatedRows

/-! # Congruence of an identity-block denominator in the first energy interval

This proves the necessary residue restriction in the equality case of
Nilsson's integral bound (Rank with unrestricted divisible errors, Theorem 9).
The zero class forces an off-diagonal error.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {R s m d : ℕ}

theorem saturated_residue (hn : Fintype.card I = s + R) (hs : 0 < s)
    (hm : 2 ≤ m) (hd : 0 < d) (A G : Matrix I I ℤ) (Z E : Matrix I I ℝ)
    (hz : Z.rank ≤ R) (ha : ∀ i j, Z i j = (A i j:ℝ) / d)
    (h : ∀ i j, Z i j + (m:ℝ) * G i j + E i j = (1 : Matrix I I ℝ) i j)
    (herr : (d:ℝ)^2 * (∑ i, ∑ j, E i j ^ 2) < s + 1) :
    (m:ℤ) ∣ (d:ℤ) - 1 ∨ (m:ℤ) ∣ (d:ℤ) + 1 ∨
      (m ∣ d ∧ ∃ i j, i ≠ j ∧ E i j ≠ 0) := by
  obtain ⟨⟨T,hT,hzero⟩,hgrid⟩ := saturated_rows hn hm hd A G Z E hz ha h herr
  have hex : ∃ i j, E i j ≠ 0 := by
    by_contra! he
    have hl := identity_integral_energy hm hd A G Z E hz ha h
    rw [hn,Nat.cast_add,add_sub_cancel_right] at hl
    simp only [he, sq, zero_mul, Finset.sum_const_zero] at hl
    exact (not_lt.mpr hl) (by positivity)
  obtain ⟨i,j,hij⟩ := hex
  have hrow : ∀ k, ∃ a : ℤ, (d:ℝ)*E i k = (a:ℝ) := by
    intro k
    rcases hgrid i k with h0|h1|h2
    · exact ⟨0,by simpa using h0⟩
    · exact ⟨1,by simpa using h1⟩
    · exact ⟨-1,by simpa using h2⟩
  choose w hw using hrow
  have hm' := saturated_minor hd G Z E hz h i T hT (fun hi => hij (hzero i hi j)) hzero w hw
  rcases hgrid i i with h0|h1|h2
  · have hwi : w i = 0 := by exact_mod_cast (hw i).symm.trans h0
    rw [hwi,sub_zero] at hm'
    exact Or.inr (Or.inr ⟨by exact_mod_cast hm',i,j,by
      rintro rfl
      exact mul_ne_zero (by positivity) hij h0,hij⟩)
  · have hwi : w i = 1 := by exact_mod_cast (hw i).symm.trans h1
    exact Or.inl (by rwa [hwi] at hm')
  · have hwi : w i = -1 := by exact_mod_cast (hw i).symm.trans h2
    exact Or.inr (Or.inl (by rwa [hwi,sub_neg_eq_add] at hm'))

theorem signed_coprime (h : (m:ℤ) ∣ (d:ℤ) - 1 ∨ (m:ℤ) ∣ (d:ℤ) + 1) :
    Nat.Coprime d m := by
  let k := Nat.gcd d m
  have hd : (k:ℤ) ∣ (d:ℤ) := by exact_mod_cast Nat.gcd_dvd_left d m
  have hm : (k:ℤ) ∣ (m:ℤ) := by exact_mod_cast Nat.gcd_dvd_right d m
  have h1 : (k:ℤ) ∣ 1 := by
    rcases h with h|h
    · simpa using dvd_sub hd (hm.trans h)
    · simpa using dvd_sub (hm.trans h) hd
  have hk : k ∣ 1 := by exact_mod_cast h1
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hk)

end TongWorld.ArithmeticCuts
end
