import TongWorld.FourDetect
import TongWorld.TriVolume

/-! # The eighth power of the tolerance at rank four -/

namespace TongWorld.ArithmeticCuts.TriCut

variable {p d : ℕ} [Fact p.Prime] {δ : ℝ} {A H F : Table 8 ℤ}

private theorem four_rank (h : CP 4 A) : (flat (reduce p A)).rank ≤ 4 := by
  obtain ⟨a,b,c,ha⟩ := h
  exact (flat_rank_mod (p:=p) Fact.out (flat A)).trans
    (flat_cp_rank Nat.one_pos a b c A (by simp [ha]))

/-- A rank-four approximation on eight labels leaves a nonsingular
sixteen-row minor on the error. Counting real ranks costs eight. -/
theorem four_grid {C : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hc : Uniform 8 p C)
    (ha : CP 4 A) (hf : Grid d δ A H F) (ht : Splits (reduce p A) (reduce p F)) :
    1 ≤ (d:ℝ)^4 * (16*(C*δ))^8 := by
  by_contra! hlt
  have hvol : (d:ℝ)^4 * (((2*8:ℕ):ℝ)*(C*δ))^8 < 1 := by norm_num; exact hlt
  rcases four_detect ht (four_rank ha) (four_rank ha.turn) (four_rank ha.turn.turn) with h|h|h
  · exact no_error_minor (m:=8) (by decide) hd hδ hC hc ha hf hvol h
  · exact no_error_minor (m:=8) (by decide) hd hδ hC hc ha.turn hf.turn hvol h
  · exact no_error_minor (m:=8) (by decide) hd hδ hC hc ha.turn.turn hf.turn.turn hvol h

end TongWorld.ArithmeticCuts.TriCut
