import TongWorld.TensorRounding
import TongWorld.MatrixRounding
import TongWorld.RoundParity

/-! # A one-unit separation between two and three copies

Without any coprimality constraint, even denominators can attain the
lower bound on the identity but not on the three-way diagonal.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

theorem diagonal_exact_rounding {s R m : ℕ} {ε : ℝ}
    (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m) (he : 0 < ε)
    (hu : (2*(s:ℝ)+1)*m ≤ Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε) (restrict : Bool) :
    let T := supportTensor (diagonalWords (Fin (s+R)))
    tensorMinimum T (CPBound R) m ε restrict = roundedBudget m s (s+R) ε false ∧
      tensorMinimum T (EveryCut R) m ε restrict = roundedBudget m s (s+R) ε false := by
  let I := Fin (s+R)
  have hn : Fintype.card I = s+R := Fintype.card_fin _
  have hblock : IndependentBlock (diagonalWords I) (· = 0) (· = 1) :=
    ⟨diagonal_separates I 1, diagonal_splice I⟩
  have hscale : (2*(s:ℝ)+1)*m ≤ Real.sqrt ((s:ℝ)/Fintype.card I) / ε := by rwa [hn]
  have aux (P : (Entries (fun _ : Fin 3 => I) → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
      (hz : ∀ Z, P Z → EveryCut R Z) :
      tensorMinimum (supportTensor (diagonalWords I)) P m ε restrict =
        roundedBudget m s (s+R) ε false := by
    have h := tensor_exact_rounding (diagonalWords I) (· = 0) (diagonal_separates I 0)
      hn hs hr hm P hp (fun Z h => hz Z h _) he hscale restrict
      (Or.inr ⟨(· = 1),hblock,fun Z h => hz Z h _⟩)
    rwa [hn] at h
  exact ⟨aux (CPBound R) (fun _ h => h) (fun _ h => cp_every_cut h),
    aux (EveryCut R) (fun _ h => cp_every_cut h) (fun _ h => h)⟩

theorem even_denominator_gap {s R u : ℕ} (hs : 0 < s) (hr : s ≤ R)
    (hu : (2*s+1)*2 ≤ u) (heven : Even u) :
    let ε := Real.sqrt ((s:ℝ) / (s+R:ℕ)) / u
    let T := supportTensor (diagonalWords (Fin (s+R)))
    identityMinimum (s+R) 2 R ε false = u ∧
      identityMinimum (s+R) 2 R ε true = u+1 ∧
      tensorMinimum T (CPBound R) 2 ε false = u+1 ∧
      tensorMinimum T (EveryCut R) 2 ε false = u+1 := by
  let ε := Real.sqrt ((s:ℝ) / (s+R:ℕ)) / u
  have hup : 0 < u := by omega
  have hn : 0 < s+R := by omega
  have hε : 0 < ε := by unfold ε; positivity
  have hscale : (2*(s:ℝ)+1)*(2:ℕ) ≤ Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε := by
    unfold ε
    rw [round_even_scale hs hn hup]
    exact_mod_cast hu
  obtain ⟨ha,hb⟩ := round_even_pair hs hn hup heven
  have hmat := identity_exact_rounding hs hr (m := 2) le_rfl hε hscale
  obtain ⟨h₁,h₂⟩ := diagonal_exact_rounding hs hr (m := 2) le_rfl hε hscale false
  exact ⟨(hmat false).trans ha,(hmat true).trans hb,h₁.trans hb,h₂.trans hb⟩

end TongWorld.ArithmeticCuts
end
