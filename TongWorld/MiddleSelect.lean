import TongWorld.PencilSelect
import TongWorld.MiddlePivot

/-! # Choosing the first mode when several kernels attain the least order -/

namespace TongWorld.ArithmeticCuts.Pencil

open TriCut

variable {n R t : ℕ} {K : Type*} [Field K]

/-- In a tie at order t, a target missing the top position requires
that the source also miss it. -/
def PreferMissing (X S : Submodule K (V n K)) (t : ℕ) : Prop :=
  ∀ i j : Fin n, i.val = t → j.val + 1 = n → Pivot S i → ¬ Pivot S j → ¬ Pivot X j

/-- The first mode has least order and wins both comparisons at the top. -/
def Preferred (A : Table n K) : Prop :=
  ∃ (t : ℕ) (f : V n K), f ∈ null A ∧ AtOrder f t ∧
    null A ≤ tail n K t ∧ null (turn A) ≤ tail n K t ∧ null (turn (turn A)) ≤ tail n K t ∧
    PreferMissing (null A) (null (turn A)) t ∧
    PreferMissing (null A) (null (turn (turn A))) t

private theorem prefer_target {X S : Submodule K (V n K)} (h : ¬ PreferMissing X S t) :
    ∃ f ∈ S, AtOrder f t ∧ ∀ Y : Submodule K (V n K), PreferMissing S Y t := by
  unfold PreferMissing at h
  push_neg at h
  obtain ⟨i,j,rfl,hj,hi,hmiss,_⟩ := h
  obtain ⟨f,hf,ht⟩ := pivot_order.mp hi
  refine ⟨f,hf,ht,?_⟩
  intro Y a b _ hb _ _
  rwa [show b = j by omega]

private theorem refine_first {A : Table n K} (h : First A) :
    Preferred A ∨ Preferred (turn A) ∨ Preferred (turn (turn A)) := by
  classical
  obtain ⟨t,f,hf,ht,hx,hy,hz⟩ := h
  by_cases h₁ : PreferMissing (null A) (null (turn A)) t
  · by_cases h₂ : PreferMissing (null A) (null (turn (turn A))) t
    · exact .inl ⟨t,f,hf,ht,hx,hy,hz,h₁,h₂⟩
    obtain ⟨g,hg,ho,hp⟩ := prefer_target h₂
    exact .inr (.inr ⟨t,g,hg,ho,hz,hx,hy,hp _,hp _⟩)
  obtain ⟨g,hg,ho,hp⟩ := prefer_target h₁
  exact .inr (.inl ⟨t,g,hg,ho,hy,hz,hx,hp _,hp _⟩)

/-- Among all kernels of least order, prefer any lacking the top pivot. -/
theorem preferred_of_three {A : Table n K} (hr : R < n) (ha : (flat A).rank ≤ R) :
    Preferred A ∨ Preferred (turn A) ∨ Preferred (turn (turn A)) := by
  rcases first_of_three hr ha with h|h|h
  · exact refine_first h
  · rcases refine_first h with h|h|h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl h
  rcases refine_first h with h|h|h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

end TongWorld.ArithmeticCuts.Pencil
