import TongWorld.CutIntegral

namespace TongWorld.ArithmeticCuts

/-- Two integer multipliers outside the zero residue suffice to absorb both
signed unit residuals, with the first multiplier divisible by d. -/
theorem residual_split {m d : ℕ}
    (h0 : ¬ (m:ℤ) ∣ (d:ℤ))
    (h1 : ¬ (m:ℤ) ∣ (d:ℤ) - 1)
    (h2 : ¬ (m:ℤ) ∣ (d:ℤ) + 1) :
    ∃ a b : ℤ, (¬ (m:ℤ) ∣ a) ∧ (¬ (m:ℤ) ∣ b) ∧ (d:ℤ) ∣ a ∧
      ∀ z : ℤ, z = 1 ∨ z = -1 →
        (∃ k : ℤ, k * ((d:ℤ)-z) = a * d) ∨ (∃ k : ℤ, k * ((d:ℤ)-z) = b * d) := by
  by_cases h : (m:ℤ) ∣ (d:ℤ) * ((d:ℤ)-1)
  · have hb : ¬ (m:ℤ) ∣ ((d:ℤ)-1) * ((d:ℤ)+1) := by
      intro hprod
      apply h1
      convert dvd_sub hprod h using 1
      ring
    refine ⟨d,((d:ℤ)-1)*((d:ℤ)+1),h0,hb,dvd_refl _,?_⟩
    rintro z (rfl|rfl)
    · exact Or.inr ⟨((d:ℤ)+1)*d,by ring⟩
    · exact Or.inr ⟨((d:ℤ)-1)*d,by ring⟩
  · refine ⟨(d:ℤ)*((d:ℤ)-1),(d:ℤ)+1,h,h2,dvd_mul_right _ _,?_⟩
    rintro z (rfl|rfl)
    · exact Or.inl ⟨(d:ℤ)*d,by ring⟩
    · exact Or.inr ⟨d,by ring⟩

end TongWorld.ArithmeticCuts
