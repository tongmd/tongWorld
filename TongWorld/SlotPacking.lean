import TongWorld.CoordinateGroups

/-! # Realizing a separate three-label defect on each singleton cut -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

abbrev SlotLabels (J : Type*) (s : ℕ) := (J × Fin s) × Fin 3

def slotCut {J : Type*} (j : J) : Option J → Prop := (· = some j)

def slotTensor (J : Type*) (s : ℕ) : Entries (fun _ : Option J => SlotLabels J s) → ℝ :=
  supportTensor (manyDiagonalWords (SlotLabels J s) J)

def slotConstraints (J : Type*) [Fintype J] (s R : ℕ)
    (Z : Entries (fun _ : Option J => SlotLabels J s) → ℝ) : Prop :=
  ∀ j : J, (tabulate (slotCut j) Z).rank ≤ R

variable {J L : Type*} {s : ℕ}

def groupConstraints [Fintype J] [Fintype L] (f : J ↪ Option L) (s R : ℕ)
    (Z : Entries (fun _ : Option L => SlotLabels J s) → ℝ) : Prop :=
  ∀ j : J, (tabulate (groupCut f j) Z).rank ≤ R

def packGroups [Fintype J] (f : J ↪ Option L) {Y : Type*} [AddCommMonoid Y] (s : ℕ)
    (M : Matrix (Fin 3) (Fin 3) Y) (x : Entries (fun _ : Option L => SlotLabels J s)) : Y :=
  ∑ g : J × Fin s, padSplice (groupWords f g) (groupCut f g.1) M x

variable [Fintype J] [Nonempty L]

private theorem energy_inst {U : Type*} (f : U → ℝ) {c : ℝ} {D D' : Fintype U}
    (h : (∑ x ∈ @Finset.univ U D, f x ^ 2) = c) :
    (∑ x ∈ @Finset.univ U D', f x ^ 2) = c := by
  rw [Subsingleton.elim D' D]
  exact h

theorem pack_energy [Fintype L] (f : J ↪ Option L) (s : ℕ)
    [D : Fintype (Entries (fun _ : Option L => SlotLabels J s))] (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ x : Entries (fun _ : Option L => SlotLabels J s), (packGroups f s M x)^2) =
      (Fintype.card J:ℝ) * s * (∑ i, ∑ j, M i j ^ 2) := by
  let P := fun g : J × Fin s => padSplice (groupWords f g) (groupCut f g.1) M
  have point (x : Entries (fun _ : Option L => SlotLabels J s)) :
      (packGroups f s M x)^2 = ∑ g : J × Fin s, (P g x)^2 := by
    change (∑ g, P g x)^2 = _
    rw [sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hx : x ∈ Set.range (splice (groupWords f g) (groupCut f g.1))
    · rw [Finset.mul_sum,Finset.sum_eq_single g,sq]
      · intro g' _ hne
        have hout := Set.disjoint_left.mp (group_disjoint f hne.symm) hx
        rw [show P g' x = 0 from pad_splice_out _ _ _ _ hout,mul_zero]
      · simp
    rw [show P g x = 0 from pad_splice_out _ _ _ _ hx,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  have hE (g : J × Fin s) : (∑ x, (P g x)^2) = ∑ i, ∑ j, M i j ^ 2 :=
    energy_inst (P g) (pad_splice_energy (groupWords f g) (groupCut f g.1) (group_separates f _ _) M)
  simp only [point]
  rw [Finset.sum_comm]
  simp only [hE,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]

/-- Replicate any feasible three-by-three matrix on s disjoint triples
per constrained coordinate. Each cut loses s dimensions of rank.
No bound is asserted on cuts containing several coordinates. -/
theorem pack_groups_feasible [Fintype L] (f : J ↪ Option L) (s : ℕ) {R m d : ℕ} {ε : ℝ}
    (hn : 3 * Fintype.card J * s = s + R)
    (hf : CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) m 2 d ε) :
    TensorFeasible (supportTensor (manyDiagonalWords (SlotLabels J s) L))
      (groupConstraints f s R) m d ε := by
  obtain ⟨hd,B,G,Z,E,hz,ha,h,hE⟩ := hf
  rw [identity_energy,Fintype.card_fin,Nat.cast_ofNat] at hE
  refine ⟨hd,packGroups f s B,packGroups f s G,packGroups f s Z,packGroups f s E,?_,?_,?_,?_⟩
  · intro j
    have hsum := group_sum_rank (s := s) f j Z hz
    rw [hn,add_comm s R] at hsum
    exact rank_bound_inst (Nat.le_of_add_le_add_right hsum)
  · intro x
    simp only [packGroups,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hx : x ∈ Set.range (splice (groupWords f g) (groupCut f g.1))
    · obtain ⟨⟨i,j⟩,rfl⟩ := hx
      rw [pad_splice_at _ _ (group_separates f _ _),pad_splice_at _ _ (group_separates f _ _)]
      exact ha i j
    rw [pad_splice_out _ _ _ _ hx,pad_splice_out _ _ _ _ hx,Int.cast_zero,zero_div]
  · intro x
    rw [← group_support f]
    simp only [packGroups,Int.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hx : x ∈ Set.range (splice (groupWords f g) (groupCut f g.1))
    · obtain ⟨⟨i,j⟩,rfl⟩ := hx
      simp only [pad_splice_at _ _ (group_separates f _ _),splice_support _ _ (group_separates f _ _)]
      by_cases hij : i = j <;> simpa [Matrix.one_apply,hij] using h i j
    have hout : x ∉ Set.range (groupWords f g) := by
      rintro ⟨i,rfl⟩
      exact hx ⟨(i,i),splice_self _ _ i⟩
    simp only [pad_splice_out _ _ _ _ hx,Int.cast_zero,mul_zero,add_zero,supportTensor,if_neg hout]
  · rw [pack_energy,support_energy]
    simp only [SlotLabels,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (Fintype.card J:ℝ)*s)).trans_eq
      (by ring)

/-- The last coordinate can be reserved without imposing a cut on it. -/
theorem pack_slots_feasible (J : Type*) [Fintype J] [Nonempty J] (s : ℕ) {R m d : ℕ} {ε : ℝ}
    (hn : 3 * Fintype.card J * s = s + R)
    (hf : CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) m 2 d ε) :
    TensorFeasible (slotTensor J s) (slotConstraints J s R) m d ε :=
  pack_groups_feasible (⟨some, Option.some_injective J⟩ : J ↪ Option J) s hn hf

end TongWorld.ArithmeticCuts
end
