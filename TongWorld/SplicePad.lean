import TongWorld.TensorSplice

/-! # Extending a matrix by zero on the complement of a splice block -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} {X : Type*} [Zero X]
    (e : I ↪ Entries A) (C : V → Prop)

/-- Place the entries of a matrix on the occupied rows and columns of a cut. -/
def padSplice (M : Matrix I I X) (x : Entries A) : X :=
  if h : x ∈ Set.range (splice e C) then M h.choose.1 h.choose.2 else 0

theorem pad_splice_at (hc : Separates e C) (M : Matrix I I X) (i j : I) :
    padSplice e C M (splice e C (i,j)) = M i j := by
  have h : splice e C (i,j) ∈ Set.range (splice e C) := Set.mem_range_self _
  rw [padSplice, dif_pos h, splice_injective e C hc h.choose_spec]

theorem pad_splice_out (M : Matrix I I X) (x : Entries A)
    (hx : x ∉ Set.range (splice e C)) : padSplice e C M x = 0 :=
  dif_neg hx

variable [Fintype V] [∀ v, Fintype (A v)] [Fintype I]

/-- Zero padding acts by the two coordinate inclusion matrices. -/
theorem pad_splice_rank (hc : Separates e C) (M : Matrix I I ℝ) :
    (tabulate C (padSplice e C M)).rank ≤ M.rank := by
  let f := Equiv.piEquivPiSubtypeProd C A
  let r (i : I) := (f (e i)).1
  let c (j : I) := (f (e j)).2
  have hr : Function.Injective r := hc.1
  have hs : Function.Injective c := hc.2
  let L : Matrix (Side A C) I ℝ := Matrix.of fun x i => if r i = x then 1 else 0
  let P : Matrix I (Side A (fun v => ¬C v)) ℝ :=
    Matrix.of fun j y => if c j = y then 1 else 0
  have hl : tabulate C (padSplice e C M) = L * M * P := by
    ext x y
    change padSplice e C M (f.symm (x,y)) = _
    by_cases h : f.symm (x,y) ∈ Set.range (splice e C)
    · obtain ⟨⟨i,j⟩,h⟩ := h
      have he : (r i,c j) = (x,y) := f.symm.injective h
      rw [← h, pad_splice_at e C hc]
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [Matrix.mul_apply, L, P, hr.eq_iff, hs.eq_iff]
    rw [pad_splice_out e C M _ h, Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : c j = y
    · have hi (i : I) : r i ≠ x :=
        fun he => h ⟨(i,j), congrArg f.symm (Prod.ext he hj)⟩
      simp [Matrix.mul_apply, L, hi]
    simp [P, hj]
  rw [hl]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Only the splice block contributes to the squared error. -/
theorem pad_splice_energy (hc : Separates e C) (M : Matrix I I ℝ) :
    (∑ x, (padSplice e C M x)^2) = ∑ i, ∑ j, M i j ^ 2 := by
  have he : (∑ p : I × I, M p.1 p.2 ^ 2) = ∑ x, (padSplice e C M x)^2 := by
    refine Fintype.sum_of_injective (splice e C) (splice_injective e C hc) _ _ ?_ ?_
    · intro x hx
      simp [pad_splice_out e C M x hx]
    · rintro ⟨i,j⟩
      simp [pad_splice_at e C hc]
  rw [← he, Fintype.sum_prod_type]

end TongWorld.ArithmeticCuts
end
