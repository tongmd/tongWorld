import TongWorld.TensorParity
import TongWorld.AlignedBudget

/-! # A one-unit denominator gap at every aligned threshold -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- At any positive multiple of m, the unrestricted identity attains the
integral threshold. The coprime identity and the three-way diagonal both
need one extra unit of denominator. -/
theorem aligned_denominator_gap {s R m u : ℕ} (hs : 0 < s) (hr : s ≤ R)
    (hm : 2 ≤ m) (hu : 0 < u) (hdv : m ∣ u) :
    let ε := Real.sqrt ((s:ℝ) / (s+R:ℕ)) / u
    let T := supportTensor (diagonalWords (Fin (s+R)))
    identityMinimum (s+R) m R ε false = u ∧
      identityMinimum (s+R) m R ε true = u+1 ∧
      tensorMinimum T (CPBound R) m ε false = u+1 ∧
      tensorMinimum T (EveryCut R) m ε false = u+1 := by
  let ε := Real.sqrt ((s:ℝ) / (s+R:ℕ)) / u
  have hn : 0 < s+R := by omega
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨ha,hb⟩ := aligned_budget hs hn hm hu hdv
  have hsmall (a : Bool) : ∀ d < roundedBudget m s (s+R) ε a,
      (d:ℝ)^2 * (ε^2*(s+R:ℕ)) < s+1 := by
    have hle : roundedBudget m s (s+R) ε a ≤ u+1 := by
      cases a
      · exact hb.le
      · exact ha.le.trans (Nat.le_succ _)
    exact fun _ hd => aligned_small_energy hs hn hu (hd.trans_le hle)
  have hmat (a : Bool) := identity_rounding_window hs hr hm he a (hsmall (!a))
  let I := Fin (s+R)
  have hcard : Fintype.card I = s+R := Fintype.card_fin _
  have hblock : IndependentBlock (diagonalWords I) (· = 0) (· = 1) :=
    ⟨diagonal_separates I 1, diagonal_splice I⟩
  have hwin : ∀ d < roundedBudget m s (Fintype.card I) ε false,
      (d:ℝ)^2 * (ε^2*Fintype.card I) < s+1 := by
    rw [hcard]
    exact hsmall false
  have aux (P : (Entries (fun _ : Fin 3 => I) → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
      (hz : ∀ Z, P Z → EveryCut R Z) :
      tensorMinimum (supportTensor (diagonalWords I)) P m ε false = u+1 := by
    have h := tensor_rounding_window (diagonalWords I) (· = 0) (diagonal_separates I 0)
      hcard hs hr hm P hp (fun Z h => hz Z h _) he hwin false
      (Or.inr ⟨(· = 1),hblock,fun Z h => hz Z h _⟩)
    rw [hcard] at h
    exact h.trans hb
  exact ⟨(hmat false).trans ha,(hmat true).trans hb,
    aux (CPBound R) (fun _ h => h) (fun _ h => cp_every_cut h),
    aux (EveryCut R) (fun _ h => cp_every_cut h) (fun _ h => h)⟩

end TongWorld.ArithmeticCuts
