import TongWorld.EvenProfile
import TongWorld.PencilSelect

/-! # Simultaneous dimension bounds on every final interval -/

namespace TongWorld.ArithmeticCuts.TriCut
open Pencil Module

variable {n t u : ℕ} {K : Type*} [Field K] {A B : Table n K}

/-- Kernel dimension remaining after forcing the first t coordinates to zero. -/
noncomputable def tailDim (A : Table n K) (t : ℕ) :=
  finrank K (null A ⊓ tail n K t : Submodule K (V n K))

theorem tailDim_pivot {i : Fin n} (hp : orders A i) (ht : t ≤ i.val) (hu : i.val < u) :
    tailDim A u < tailDim A t := by
  by_contra! he
  have hs : null A ⊓ tail n K u ≤ null A ⊓ tail n K t :=
    inf_le_inf_left _ (tail_anti (ht.trans hu.le))
  have heq := Submodule.eq_of_le_of_finrank_le hs he
  obtain ⟨x,hx,hne,hlo⟩ := hp
  have hx' : x ∈ null A ⊓ tail n K t :=
    ⟨hx,fun j hj => hlo j (Fin.lt_def.mpr (hj.trans_le ht))⟩
  rw [← heq] at hx'
  exact hne (hx'.2 i hu)

/-- The two subspaces on the final interval are disjoint, including
when their echelon bases have a common leading position. -/
theorem split_tail_dim [NeZero n] (h : Splits A B) (ht : t ≤ n) :
    tailDim A t + tailDim B t ≤ n-t := by
  have hi : null A ⊓ null B = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    funext i
    have he : ∑ j, x j * (A j i.rev 0 + B j i.rev 0) = 0 := by
      simp only [mul_add,Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (congrFun hx.1 (i.rev,0)) (congrFun hx.2 (i.rev,0))).trans
        (zero_add _)
    have hiff (j : Fin n) : j.val+i.rev.val+(0 : Fin n).val+1=n ↔ j=i := by
      rw [Fin.val_rev,Fin.val_zero]
      omega
    unfold Splits at h
    simpa only [h,hiff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true] using he
  let P := null A ⊓ tail n K t
  let Q := null B ⊓ tail n K t
  have hbot : P ⊓ Q = ⊥ := by
    apply eq_bot_iff.mpr
    exact (inf_le_inf inf_le_left inf_le_left).trans_eq hi
  have hd := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hle : P ⊔ Q ≤ tail n K t := sup_le inf_le_right inf_le_right
  have hdim := Submodule.finrank_mono hle
  rw [hbot,finrank_bot,add_zero] at hd
  rw [hd,tail_rank _ ht] at hdim
  exact hdim

/-- Two pivots through c on the same summand, after a cyclic rotation. -/
def LowPair (c : ℕ) (A : Table n K) : Prop :=
  LowAt c A ∧ LowAt c (turn A)

theorem split_pair [NeZero n] {a b c : ℕ} (h : Splits A B) (hc : c < n)
    (hab : a+b ≤ n+c) (ha : (flat A).rank ≤ a) (hb : (flat B).rank ≤ b)
    (ha' : (flat (turn A)).rank ≤ a) (hb' : (flat (turn B)).rank ≤ b)
    (ha'' : (flat (turn (turn A))).rank ≤ a) (hb'' : (flat (turn (turn B))).rank ≤ b) :
    (LowPair c A ∨ LowPair c (turn A) ∨ LowPair c (turn (turn A))) ∨
    (LowPair c B ∨ LowPair c (turn B) ∨ LowPair c (turn (turn B))) := by
  rcases split_low h hc hab ha hb with h₁|h₁ <;>
    rcases split_low h.turn hc hab ha' hb' with h₂|h₂ <;>
    rcases split_low h.turn.turn hc hab ha'' hb'' with h₃|h₃
  · exact .inl (.inl ⟨h₁,h₂⟩)
  · exact .inl (.inl ⟨h₁,h₂⟩)
  · exact .inl (.inr (.inr ⟨h₃,h₁⟩))
  · exact .inr (.inr (.inl ⟨h₂,h₃⟩))
  · exact .inl (.inr (.inl ⟨h₂,h₃⟩))
  · exact .inr (.inr (.inr ⟨h₃,h₁⟩))
  · exact .inr (.inl ⟨h₁,h₂⟩)
  · exact .inr (.inl ⟨h₁,h₂⟩)

end TongWorld.ArithmeticCuts.TriCut
