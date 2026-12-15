import TongWorld.PencilOrder
import TongWorld.TriVolume

/-! # Selecting the least order among three flattening kernels -/

namespace TongWorld.ArithmeticCuts.Pencil
open Module TriCut

variable {n R : ℕ} {K : Type*} [Field K]

def null (A : Table n K) := LinearMap.ker (flat A).vecMulLinear

theorem null_size (A : Table n K) : (flat A).rank + finrank K (null A) = n :=
  kernel_size (flat A)

/-- The first mode attains the least order among all three kernels. -/
def First (A : Table n K) : Prop :=
  ∃ (t : ℕ) (f : V n K), f ∈ null A ∧ AtOrder f t ∧
    null A ≤ tail n K t ∧ null (turn A) ≤ tail n K t ∧ null (turn (turn A)) ≤ tail n K t

/-- One short flattening suffices. The two other kernels may be trivial. -/
theorem first_of_three {A : Table n K} (hr : R < n) (ha : (flat A).rank ≤ R) :
    First A ∨ First (turn A) ∨ First (turn (turn A)) := by
  classical
  let S (x : V n K) := x ∈ null A ∨ x ∈ null (turn A) ∨ x ∈ null (turn (turn A))
  let I := Finset.univ.filter fun i : Fin n => ∃ x, S x ∧ x i ≠ 0
  have hn : I.Nonempty := by
    have hdim := null_size A
    obtain ⟨i,⟨x,hx,hi⟩,_⟩ := pivot_many (P:=null A) (m:=0) (by omega) Fin.elim0
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Or.inl hx,hi.1⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image I Fin.val hn
  have htail {x : V n K} (h : S x) : x ∈ tail n K i.val := by
    intro j hj
    by_contra hne
    exact not_le_of_gt hj (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,h,hne⟩))
  obtain ⟨f,hf,hne⟩ := (Finset.mem_filter.mp hi).2
  have ho : AtOrder f i.val := ⟨htail hf,i,rfl,hne⟩
  have h₁ : null A ≤ tail n K i.val := fun _ h => htail (.inl h)
  have h₂ : null (turn A) ≤ tail n K i.val := fun _ h => htail (.inr (.inl h))
  have h₃ : null (turn (turn A)) ≤ tail n K i.val := fun _ h => htail (.inr (.inr h))
  rcases hf with h|h|h
  · exact .inl ⟨_,f,h,ho,h₁,h₂,h₃⟩
  · exact .inr (.inl ⟨_,f,h,ho,h₂,h₃,h₁⟩)
  · exact .inr (.inr ⟨_,f,h,ho,h₃,h₁,h₂⟩)

end TongWorld.ArithmeticCuts.Pencil
