import TongWorld.RoundBudget

/-! # The cost of excluding the zero residue -/

namespace TongWorld.ArithmeticCuts

/-- The signed budget exceeds the budget allowing zero exactly when the
latter is divisible by m. In this case the next denominator suffices. -/
theorem rounded_neighbors {m s N : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hs : 0 < s) (hn : 0 < N) (he : 0 < ε) :
    let d := roundedBudget m s N ε true
    let b := roundedBudget m s N ε false
    d ≤ b ∧ b ≤ d+1 ∧ (d < b ↔ m ∣ d) := by
  let d := roundedBudget m s N ε true
  let b := roundedBudget m s N ε false
  obtain ⟨hd,hde,hdr⟩ := roundedBudget_spec hm hs hn he true
  obtain ⟨hb,hbe,hbr⟩ := roundedBudget_spec hm hs hn he false
  have hsign : (m:ℤ) ∣ (b:ℤ)-1 ∨ (m:ℤ) ∣ (b:ℤ)+1 := by simpa [b] using hbr
  have hdb : d ≤ b := by
    unfold d roundedBudget
    apply Nat.sInf_le
    exact ⟨hb,hbe,hsign.imp_right Or.inl⟩
  refine ⟨hdb,?_⟩
  by_cases hdiv : m ∣ d
  · have hdiv' : (m:ℤ) ∣ (d:ℤ) := Int.natCast_dvd_natCast.mpr hdiv
    have hlt : d < b := by
      refine lt_of_le_of_ne hdb fun h => ?_
      rw [← h] at hsign
      have h1 : (m:ℤ) ∣ 1 := by
        rcases hsign with hminus|hplus
        · simpa using dvd_sub hdiv' hminus
        · simpa using dvd_sub hplus hdiv'
      have hle := Nat.le_of_dvd Nat.one_pos (show m ∣ 1 by exact_mod_cast h1)
      omega
    refine ⟨?_,⟨fun _ => hdiv,fun _ => hlt⟩⟩
    unfold roundedBudget
    apply Nat.sInf_le
    refine ⟨Nat.succ_pos d,?_,Or.inl ?_⟩
    · exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_succ d)) 2)).trans hde
    · simpa [d,roundedBudget] using hdiv'
  · have hbd : b ≤ d := by
      unfold b roundedBudget
      apply Nat.sInf_le
      refine ⟨hd,hde,?_⟩
      rcases hdr with h|h|⟨_,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact (hdiv h).elim
    exact ⟨hbd.trans (Nat.le_succ _),
      ⟨fun h => (not_lt_of_ge hbd h).elim,fun h => (hdiv h).elim⟩⟩

end TongWorld.ArithmeticCuts
