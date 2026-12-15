import TongWorld.KernelIncidence
import TongWorld.LatticeBoxes
import Mathlib.Data.Real.Basic

/-!
# Short relations for a uniform kernel of index n

Double count incidences in a short box and in a complete residue box.
The axis order is allowed to vary with the kernel. Its d-th power
cancels in the comparison, so the proof works at composite indices.
-/

namespace TongWorld.RecordQuotient
open LocalLatticeClock
open scoped Classical
noncomputable section

variable {d : ℕ} {X : Type*}

def HasShort (R : ℕ) (L : IndexKernel d X) : Prop :=
  ∃ x : Lattice d, x ≠ 0 ∧ length₁ x ≤ R ∧ x ∈ L.val

private theorem short_subset (R : ℕ) (L : IndexKernel d X) (h : HasShort R L) :
    0 < ((shortBox d R).filter (fun x => x ∈ L.val)).card := by
  obtain ⟨x,hx,hlen,hmem⟩ := h
  refine Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr
    ⟨mem_shortBox.mpr ⟨hx,fun j => ?_⟩,hmem⟩⟩
  exact le_trans (Finset.single_le_sum (f := fun j => (x j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hlen

/-- Bound the total number of short nonzero vectors over all index-n
kernels, counting repeated incidences. -/
theorem short_box_incidence (X : Type*) [Fintype (IndexKernel d X)]
    (hn : 0 < Nat.card X) (i : Fin d) (R : ℕ) :
    (∑ L : IndexKernel d X, ((shortBox d R).filter (fun x => x ∈ L.val)).card) *
      Nat.card X ≤ (3*R)^d * Fintype.card (IndexKernel d X) := by
  let B (L : IndexKernel d X) := ((shortBox d R).filter
    (fun x => ∀ j, (axisOrder L.val i:ℤ) ∣ x j)).card
  let C (L : IndexKernel d X) := (Finset.univ.filter (fun x : Fin d → Fin (Nat.card X) =>
    ∀ j, (axisOrder L.val i:ℤ) ∣ ((x j).val:ℤ))).card
  have hp (L : IndexKernel d X) : B L * (Nat.card X)^d ≤ (3*R)^d * C L := by
    have hk : axisOrder L.val i ∣ Nat.card X :=
      (axisOrder_dvd L.val i).trans (dvd_of_eq L.property)
    have hk0 := Nat.pos_of_dvd_of_pos hk hn
    have he : C L * axisOrder L.val i ^ d = (Nat.card X)^d :=
      residue_multiple_count d hk0 hk
    rw [← he, Nat.mul_comm (C L), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (axis_box_count d R hk0)
  have hs : (∑ L, B L) * (Nat.card X)^d ≤ (3*R)^d * ∑ L, C L := by
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun L _ => hp L
  have hz : (∑ L, C L) * Nat.card X =
      Fintype.card (IndexKernel d X) * (Nat.card X)^d := axis_residue_sum X i hn
  rw [kernel_box_sum X i (shortBox d R) (fun x => x)]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn d)
  calc
    _ = ((∑ L, B L) * (Nat.card X)^d) * Nat.card X := Nat.mul_right_comm _ _ _
    _ ≤ ((3*R)^d * ∑ L, C L) * Nat.card X := Nat.mul_le_mul_right _ hs
    _ = _ := by rw [Nat.mul_assoc,hz,← Nat.mul_assoc]

/-- This formulation uses cardinalities and works for any finite
nonempty alphabet X, with the index n defined as its size. -/
theorem short_relation_count (o : X) [Finite X] (hd : 0 < d) (R : ℕ) :
    Nat.card {L : IndexKernel d X // HasShort R L} * Nat.card X ≤
      (3*R)^d * Nat.card (IndexKernel d X) := by
  letI : Nonempty X := ⟨o⟩
  letI : Finite (IndexKernel d X) := kernels_finite o
  letI := Fintype.ofFinite (IndexKernel d X)
  rw [Nat.card_eq_fintype_card (α := {L : IndexKernel d X // HasShort R L}),
      Nat.card_eq_fintype_card (α := IndexKernel d X), Fintype.card_subtype, Finset.card_filter]
  apply le_trans _ (short_box_incidence X Nat.card_pos ⟨0,hd⟩ R)
  refine Nat.mul_le_mul_right _ (Finset.sum_le_sum ?_)
  intro L _
  split
  · exact short_subset R L (by assumption)
  · exact Nat.zero_le _

theorem indexKernel_pos (o : X) [Finite X] (hd : 0 < d) :
    0 < Nat.card (IndexKernel d X) := by
  have hp := world_count_pos o hd
  rw [world_count] at hp
  exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp)

/-- The probability of a nonzero relation of length at most R for
a uniform kernel of index n is at most (3R)^d/n. -/
theorem short_relation_bound (o : X) [Finite X] (hd : 0 < d) (R : ℕ) :
    (Nat.card {L : IndexKernel d X // HasShort R L} : ℝ) /
        Nat.card (IndexKernel d X) ≤
      (3*(R:ℝ))^d / Nat.card X := by
  letI : Nonempty X := ⟨o⟩
  have hp := indexKernel_pos o hd
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.card_pos (α := X))]
  exact_mod_cast short_relation_count o hd R

theorem noShort_iff (r : ℕ) (L : IndexKernel d X) :
    NoShort (projection L.val) r ↔ ¬HasShort (4*r) L := by
  unfold NoShort HasShort
  have hmem (x : Lattice d) : projection L.val x = 0 ↔ x ∈ L.val := QuotientAddGroup.eq_zero_iff _
  simp only [hmem]
  constructor
  · rintro h ⟨x,hx,hs,hL⟩
    exact hx (h x hs hL)
  · exact fun h x hs hL => by_contra fun hx => h ⟨x,hx,hs,hL⟩

end
end TongWorld.RecordQuotient
