import TongWorld.PencilRank
import TongWorld.PencilBound
import TongWorld.PencilWitness
import TongWorld.TriThreshold

/-! # A linear period threshold for a full three-slice minor -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut Module

variable {n R : ℕ} {K : Type*} [Field K] [Fintype K] {A B : Table n K}

private theorem first_detect (hr : 2 ≤ R) (hn : 3*R ≤ n+2)
    (h : Splits A B) (h₁ : (flat A).rank ≤ R) (h₂ : (flat (turn A)).rank ≤ R)
    (h₃ : (flat (turn (turn A))).rank ≤ R) (hmin : First A) :
    Detected n B := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨t,f,hf,ht,hx,hy,hz⟩ := hmin
  have hd (U : Table n K) (hU : (flat U).rank ≤ R) : n ≤ finrank K (null U) + R := by
    have := null_size U
    omega
  obtain ⟨g,hg,hY,hZ⟩ := bounded_pair hr hn _ _ _ (hd A h₁) (hd _ h₂) (hd _ h₃) ht hx hy hz
  have ht' : t ≤ n := by obtain ⟨i,rfl,_⟩ := ht.2; omega
  exact bridge B f g (by omega) (block_rank ht' _ _ _ (ker_slice h hf ht)
    (left_witness h hf hg ht hY) (right_witness h hf hg ht hZ))

/-- A split with three short numerator flattenings forces a full minor.
Only the numerator needs flattening hypotheses. -/
theorem detect (hr : 2 ≤ R) (hn : 3*R ≤ n+2)
    (h : Splits A B) (h₁ : (flat A).rank ≤ R) (h₂ : (flat (turn A)).rank ≤ R)
    (h₃ : (flat (turn (turn A))).rank ≤ R) :
    Detected n B ∨ Detected n (turn B) ∨ Detected n (turn (turn B)) := by
  rcases first_of_three (by omega : R < n) h₁ with ha|ha|ha
  · exact Or.inl (first_detect hr hn h h₁ h₂ h₃ ha)
  · exact Or.inr (Or.inl (first_detect hr hn h.turn h₂ h₃ h₁ ha))
  · exact Or.inr (Or.inr (first_detect hr hn h.turn.turn h₃ h₁ h₂ ha))

theorem full (K : Type*) [Field K] [Fintype K] (hr : 2 ≤ R) (hn : 3*R ≤ n+2) :
    FullTest n R K := by
  intro A B h h₁ _ h₂ _ h₃ _
  exact detect hr hn h h₁ h₂ h₃

end TongWorld.ArithmeticCuts.Pencil
