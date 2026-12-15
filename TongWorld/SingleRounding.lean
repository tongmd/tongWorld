import TongWorld.ResidualGap
import TongWorld.DoubleBudget
import TongWorld.MatrixRounding

/-! # Uniform rounding for one cut

Every feasible denominator below the rounded budget incurs at least
twice the minimum integral energy. The sufficient threshold does not
depend on the rank or on the support size.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical
variable {s R m d : ℕ} {ε : ℝ}

theorem identity_below_budget (hm : 2 ≤ m) (restrict : Bool)
    (hf : CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R d ε)
    (hc : restrict = true → Nat.Coprime d m)
    (hlt : d < roundedBudget m s (s+R) ε (!restrict)) :
    2*(s:ℝ) ≤ (d:ℝ)^2 * (ε^2*(s+R:ℕ)) := by
  have lo := identity_integral_lower hm hf
  rw [Fintype.card_fin,show (↑(s+R:ℕ):ℝ) - R = s by push_cast; ring] at lo
  obtain ⟨hd,A,G,Z,E,hz,ha,h,hE⟩ := hf
  rw [identity_energy,Fintype.card_fin] at hE
  have hbad : ¬ ((m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1 ∨
      ((!restrict) = true ∧ m ∣ d)) := by
    intro hres
    apply not_le_of_gt hlt
    unfold roundedBudget
    apply Nat.sInf_le
    exact ⟨hd,lo,hres⟩
  have h0 : ¬ m ∣ d := by
    intro hdiv
    cases restrict
    · exact hbad (Or.inr (Or.inr ⟨rfl,hdiv⟩))
    · have := Nat.eq_one_of_dvd_coprimes (hc rfl) hdiv (dvd_refl m)
      omega
  have gap := identity_double_energy (Fintype.card_fin (s+R)) hm hd h0
    (fun hx => hbad (Or.inl hx)) (fun hx => hbad (Or.inr (Or.inl hx))) A G Z E hz ha h
  exact gap.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))

theorem identity_budget_upper (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (he : 0 < ε) (restrict : Bool) :
    identityMinimum (s+R) m R ε restrict ≤ roundedBudget m s (s+R) ε (!restrict) := by
  let D := roundedBudget m s (s+R) ε (!restrict)
  obtain ⟨hd,herr,hres⟩ := roundedBudget_spec hm hs (show 0 < s+R by omega) he (!restrict)
  unfold identityMinimum cutMinimum
  apply Nat.sInf_le
  by_cases hsign : (m:ℤ) ∣ (D:ℤ) - 1 ∨ (m:ℤ) ∣ (D:ℤ) + 1
  · exact ⟨identity_signed_upper hs hr hm hd hsign herr,fun _ => signed_coprime hsign⟩
  rcases hres with h|h|⟨h0,hdv⟩
  · exact (hsign (Or.inl h)).elim
  · exact (hsign (Or.inr h)).elim
  exact ⟨identity_zero_upper hr hd hdv herr,fun hc => by simp [hc] at h0⟩

theorem identity_uniform_rounding (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : (3*(m:ℝ)-2) / Real.sqrt 2 < Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε)
    (restrict : Bool) :
    identityMinimum (s+R) m R ε restrict = roundedBudget m s (s+R) ε (!restrict) := by
  refine le_antisymm (identity_budget_upper hs hr hm he restrict) (le_of_not_gt ?_)
  intro hlt
  have hf := (identity_minimum_spec (K := 1) (by decide) (N := s+R) (R := R)
    (by omega) hm he restrict).1
  exact not_le_of_gt (below_rounded_three_minus_two hm hs (by omega) he hu hlt)
    (identity_below_budget hm restrict hf.1 hf.2 hlt)

theorem shared_uniform_rounding {W J : Type*} [Fintype W] [Fintype J]
    (S : J → Finset W) (q : J → ℕ) (C : Finset W) (hpos : ∀ j, 0 < q j)
    (hn : crossingDimension S q C = s + R) (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : (3*(m:ℝ)-2) / Real.sqrt 2 < Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε)
    (restrict : Bool) :
    cutMinimum (sharedIndexCut S q C) m R ε restrict =
      roundedBudget m s (s+R) ε (!restrict) := by
  rw [shared_index_minimum S q C hpos,hn]
  exact identity_uniform_rounding hs hr hm he hu restrict

end TongWorld.ArithmeticCuts
end
