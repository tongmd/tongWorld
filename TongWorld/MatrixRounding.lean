import TongWorld.TensorDiagonal
import TongWorld.SaturatedResidue
import TongWorld.MatrixZeroUpper
import TongWorld.RoundBudget

/-! # The first attainable denominator for the identity matrix

At sufficiently high precision, the equality classes of Nilsson's
integral bound determine the minimum. The coprimality constraint removes
exactly the zero residue from the list of candidate denominators.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

theorem identity_rounding_window {s R m : ℕ} {ε : ℝ}
    (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m) (he : 0 < ε)
    (restrict : Bool) (hsmall : ∀ d < roundedBudget m s (s+R) ε (!restrict),
      (d:ℝ)^2 * (ε^2*(s+R:ℕ)) < s+1) :
    identityMinimum (s+R) m R ε restrict = roundedBudget m s (s+R) ε (!restrict) := by
  let D := roundedBudget m s (s+R) ε (!restrict)
  let I := Fin (s+R)
  let S := {d : ℕ | CutFeasible (1 : Matrix I I ℝ) m R d ε ∧
    (restrict = true → Nat.Coprime d m)}
  have hn : 0 < s+R := by omega
  have hmem : D ∈ S := by
    obtain ⟨hd,herr,hres⟩ := roundedBudget_spec hm hs hn he (!restrict)
    by_cases hsign : (m:ℤ) ∣ (D:ℤ) - 1 ∨ (m:ℤ) ∣ (D:ℤ) + 1
    · exact ⟨identity_signed_upper hs hr hm hd hsign herr,fun _ => signed_coprime hsign⟩
    rcases hres with h|h|⟨h0,hdv⟩
    · exact (hsign (Or.inl h)).elim
    · exact (hsign (Or.inr h)).elim
    exact ⟨identity_zero_upper hr hd hdv herr,fun hc => by simp [hc] at h0⟩
  change sInf S = D
  refine le_antisymm (Nat.sInf_le hmem) (le_of_not_gt ?_)
  intro hd'
  obtain ⟨hf,hcop⟩ := Nat.sInf_mem (show S.Nonempty from ⟨D,hmem⟩)
  have lo := identity_integral_lower hm hf
  have hcard : Fintype.card I = s+R := Fintype.card_fin _
  rw [hcard,show (↑(s+R:ℕ):ℝ) - R = s by push_cast; ring] at lo
  obtain ⟨hd,A,G,Z,E,hz,ha,h,hE⟩ := hf
  rw [identity_energy,hcard] at hE
  have ht := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hE (sq_nonneg ((sInf S : ℕ):ℝ)))
    (hsmall _ hd')
  have hr' := saturated_residue hcard hs hm hd A G Z E hz ha h ht
  apply not_le_of_gt hd'
  unfold D roundedBudget
  apply Nat.sInf_le
  refine ⟨hd,lo,hr'.imp_right (Or.imp_right ?_)⟩
  rintro ⟨hdv,_⟩
  refine ⟨?_,hdv⟩
  cases restrict
  · rfl
  · have h1 := Nat.eq_one_of_dvd_coprimes (hcop rfl) hdv (dvd_refl m)
    omega

theorem identity_exact_rounding {s R m : ℕ} {ε : ℝ}
    (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m) (he : 0 < ε)
    (hu : (2*(s:ℝ)+1)*m ≤ Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε) (restrict : Bool) :
    identityMinimum (s+R) m R ε restrict = roundedBudget m s (s+R) ε (!restrict) := by
  exact identity_rounding_window hs hr hm he restrict
    (fun _ hd => below_rounded_energy hm hs (by omega) he hu hd)

end TongWorld.ArithmeticCuts
end
