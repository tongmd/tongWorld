import TongWorld.TensorAsymptotics

/-! # Exact equivalence of a single tensor cut and its matrix problem -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]

/-- Regrouping coordinates preserves the full feasible set, including
the integral numerator, correction and squared error. -/
theorem one_cut_feasible {m R d : ℕ} {ε : ℝ} (C : V → Prop) (T : Entries A → ℝ) :
    TensorFeasible T (fun Z => (tabulate C Z).rank ≤ R) m d ε ↔
      CutFeasible (tabulate C T) m R d ε := by
  constructor
  · rintro ⟨hd,B,G,Z,E,hz,ha,h,hE⟩
    exact tensor_on_cut C B G hd hz ha h hE
  rintro ⟨hd,B,G,Z,E,hz,ha,h,hE⟩
  let f := Equiv.piEquivPiSubtypeProd C A
  let pull {K : Type} (M : Matrix (Side A C) (Side A (fun v => ¬C v)) K)
      (x : Entries A) := M (f x).1 (f x).2
  have htab (M : Matrix (Side A C) (Side A (fun v => ¬C v)) ℝ) :
      tabulate C (pull M) = M := by
    ext i j
    change M (f (f.symm (i,j))).1 (f (f.symm (i,j))).2 = M i j
    rw [f.apply_symm_apply]
  refine ⟨hd,pull B,pull G,pull Z,pull E,
    by change (tabulate C (pull Z)).rank ≤ R; rwa [htab],
    fun x => ha (f x).1 (f x).2,?_,?_⟩
  · intro x
    exact (h (f x).1 (f x).2).trans (congrArg T (f.symm_apply_apply x))
  · have hsum (D : Entries A → ℝ) :
        (∑ i, ∑ j, (tabulate C D i j)^2) = ∑ x, D x ^ 2 := by
      have h' := f.symm.sum_comp (fun x => D x ^ 2)
      rw [Fintype.sum_prod_type] at h'
      exact h'
    rwa [← hsum (pull E), ← hsum T, htab]

/-- On a separating cut the minimum is exactly the identity minimum
for either denominator convention. -/
theorem one_cut_minimum [Fintype I] [Nonempty I]
    (e : I ↪ Entries A) (C : V → Prop) (hc : Separates e C) (m R : ℕ)
    (ε : ℝ) (restrict : Bool) :
    tensorMinimum (supportTensor e) (fun Z => (tabulate C Z).rank ≤ R) m ε restrict =
      identityMinimum (Fintype.card I) m R ε restrict := by
  unfold tensorMinimum identityMinimum cutMinimum
  apply congrArg sInf
  ext d
  simp only [Set.mem_setOf_eq]
  rw [one_cut_feasible, separating_cut_identity e C hc, identity_feasible_fin (I := I) rfl]

end TongWorld.ArithmeticCuts
