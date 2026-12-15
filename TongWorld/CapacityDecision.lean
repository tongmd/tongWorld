import TongWorld.LevelDecision
import TongWorld.CapacityMinimum

/-! # Computing the minimum over the finite denominator range -/

namespace TongWorld.ArithmeticCuts

/-- Scan a half-open interval in increasing order, stopping at the first hit. -/
private def firstLevel (test : ℕ → Bool) (fallback : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => fallback
  | d, n+1 => if test d then d else firstLevel test fallback (d+1) n

private theorem first_level_spec (test : ℕ → Bool) (b start n : ℕ) :
    let a := firstLevel test b start n
    (a = b ∨ (start ≤ a ∧ a < start+n ∧ test a = true)) ∧
      ∀ d, start ≤ d → d < start+n → test d = true → a ≤ d := by
  induction n generalizing start with
  | zero =>
    refine ⟨Or.inl rfl,?_⟩
    intro d hd hlt
    omega
  | succ n ih =>
    dsimp only [firstLevel]
    split
    · rename_i h
      exact ⟨Or.inr ⟨le_rfl,by omega,h⟩,fun _ hd _ _ => hd⟩
    · rename_i h
      obtain ⟨hmem,hmin⟩ := ih (start+1)
      constructor
      · rcases hmem with hmem | ⟨hl,hr,ht⟩
        · exact Or.inl hmem
        · exact Or.inr ⟨by omega,by omega,ht⟩
      · intro d hd hlt ht
        have hne : start ≠ d := fun he => h (he.symm ▸ ht)
        exact hmin d (by omega) (by omega) ht

/-- The fallback b is the first signed denominator. Skip larger denominators
and those excluded by the chosen coprimality convention. -/
def capacityDecision (N R m b : ℕ) (t : ℕ → ℕ) (restrict : Bool) : ℕ :=
  firstLevel (fun d => decide (restrict = true → Nat.Coprime d m) &&
    levelDecision N R m d (t d)) b 1 (min (b-1) (3*m-2))

/-- The integer search computes the real capacity minimum when given the
signed fallback and the floors of the grid-energy allowances. -/
theorem capacity_decision {N s R m b : ℕ} {ε : ℝ} {t : ℕ → ℕ}
    (hm : 2 ≤ m) (hb : b = roundedBudget m s N ε false)
    (ht : ∀ d, t d = ⌊(d:ℝ)^2*(ε^2*N)⌋₊) (restrict : Bool) :
    capacityDecision N R m b t restrict = capacityMinimum (Fin N) s R m ε restrict := by
  let test (d : ℕ) := decide (restrict = true → Nat.Coprime d m) &&
    levelDecision N R m d (t d)
  let n := min (b-1) (3*m-2)
  let a := firstLevel test b 1 n
  let S := {d : ℕ | d = b ∨ (0 < d ∧ d ≤ 3*m-2 ∧
    (restrict = true → Nat.Coprime d m) ∧ CapacityTest (Fin N) R m d ε)}
  have htest (d : ℕ) (hd : 0 < d) :
      test d = true ↔ (restrict = true → Nat.Coprime d m) ∧ CapacityTest (Fin N) R m d ε := by
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, level_decision hm hd (ht d)]
  obtain ⟨hmem,hmin⟩ := first_level_spec test b 1 n
  change a = b ∨ (1 ≤ a ∧ a < 1+n ∧ test a = true) at hmem
  have ha : a ≤ b := by unfold n at hmem; omega
  have haS : a ∈ S := by
    rcases hmem with ha' | ⟨hpos,hbound,hpass⟩
    · exact Or.inl ha'
    · exact Or.inr ⟨hpos,by unfold n at hbound; omega,(htest a hpos).mp hpass⟩
  unfold capacityMinimum
  rw [Fintype.card_fin, ← hb]
  change a = sInf S
  refine le_antisymm ?_ (Nat.sInf_le haS)
  have hS := Nat.sInf_mem (show S.Nonempty from ⟨a,haS⟩)
  by_cases h : b ≤ sInf S
  · exact ha.trans h
  rcases hS with heq | ⟨hpos,hbound,hrest⟩
  · exact ha.trans_eq heq.symm
  · exact hmin _ hpos (by unfold n; omega) ((htest _ hpos).mpr hrest)

end TongWorld.ArithmeticCuts
