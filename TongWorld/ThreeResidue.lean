import TongWorld.CutIntegral

/-! # Five possible residues for a two-by-two determinant -/

namespace TongWorld.ArithmeticCuts

/-- With squared norm at most two, a nonscalar integral residual has
only five possible characteristic polynomials. -/
theorem three_residue {m d : ℕ} {a b c e : ℤ}
    (hc : a^2+b^2+c^2+e^2 ≤ 2)
    (hs : a = e → a ≠ 0 → b = 0 → c = 0 → False)
    (hdiv : (m:ℤ) ∣ ((d:ℤ)-a)*((d:ℤ)-e) - b*c) :
    (m:ℤ) ∣ (d:ℤ)^2 ∨ (m:ℤ) ∣ (d:ℤ)*((d:ℤ)-1) ∨
      (m:ℤ) ∣ (d:ℤ)*((d:ℤ)+1) ∨ (m:ℤ) ∣ (d:ℤ)^2-1 ∨ (m:ℤ) ∣ (d:ℤ)^2+1 := by
  rw [show ((d:ℤ)-a)*((d:ℤ)-e) - b*c =
    (d:ℤ)^2 - d*(a+e) + (a*e-b*c) by ring] at hdiv
  have hlo : -1 ≤ a*e-b*c := by
    nlinarith only [hc,sq_nonneg (a+e),sq_nonneg (b-c)]
  have hhi : a*e-b*c ≤ 1 := by
    nlinarith only [hc,sq_nonneg (a-e),sq_nonneg (b+c)]
  have hz (x : ℤ) (hx : x^2 ≤ 0) : x = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x))
  have cases : a*e-b*c = -1 ∨ a*e-b*c = 0 ∨ a*e-b*c = 1 := by omega
  rcases cases with h|h|h
  · have ht : a+e = 0 := hz _ (by nlinarith only [hc,h,sq_nonneg (b-c)])
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    rw [ht,h] at hdiv
    simpa [sub_eq_add_neg] using hdiv
  · have ht : (a+e)^2 ≤ 2 := by nlinarith only [hc,h,sq_nonneg (b-c)]
    have hlo' : ¬ a+e ≤ -2 := by
      intro hle
      nlinarith only [ht,hle,sq_nonneg (a+e+2)]
    have hhi' : ¬ 2 ≤ a+e := by
      intro hle
      nlinarith only [ht,hle,sq_nonneg (a+e-2)]
    have tr : a+e = 0 ∨ a+e = 1 ∨ a+e = -1 := by omega
    rcases tr with ht|ht|ht
    · left
      simpa [ht,h] using hdiv
    · refine Or.inr (Or.inl ?_)
      rw [ht,h] at hdiv
      convert hdiv using 1
      ring
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [ht,h] at hdiv
      convert hdiv using 1
      ring
  · have hae : a = e := sub_eq_zero.mp (hz _ (by nlinarith only [hc,h,sq_nonneg (b+c)]))
    have ha : a = 0 := by
      by_cases hne : a = 0
      · exact hne
      have ha' : 1 ≤ a^2 := (one_le_sq_iff_one_le_abs a).mpr (Int.one_le_abs hne)
      rw [← hae] at hc
      exfalso
      exact hs hae hne (hz _ (by linarith only [hc,ha',sq_nonneg c]))
        (hz _ (by linarith only [hc,ha',sq_nonneg b]))
    have ht : a+e = 0 := by omega
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    simpa [ht,h] using hdiv

end TongWorld.ArithmeticCuts
