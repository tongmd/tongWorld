import TongWorld.CutBudget
import TongWorld.SharedIndexCuts

/-!
# Exact feasibility on a product of shared indices

For each denominator, a cut approximation restricts to at least one
identity block at the same relative error. Conversely one identity
approximation can be copied into all blocks at no rank cost. Zero padding
does not change the admissible set.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

variable {X Y U V I : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty U] [Nonempty V]
    (r : U × I ↪ X) (c : V × I ↪ Y)
    {m d R : ℕ} {ε : ℝ}

private def replicateCut {α : Type*} [Zero α] (B : Matrix I I α) : Matrix X Y α :=
  Matrix.of fun x y =>
    if x ∈ Set.range r ∧ y ∈ Set.range c then
      B (Function.invFun r x).2 (Function.invFun c y).2
    else 0

omit [DecidableEq I] [Fintype X] [Fintype Y] in
private theorem replicate_at {α : Type*} [Zero α] (B : Matrix I I α) (a : U) (b : V) (i j : I) :
    replicateCut r c B (r (a,i)) (c (b,j)) = B i j := by
  simp [replicateCut,Set.mem_range_self,Function.leftInverse_invFun r.injective _,
    Function.leftInverse_invFun c.injective _]

omit [DecidableEq I] [Fintype X] [Fintype Y] in
private theorem replicate_zero {α : Type*} [Zero α] (B : Matrix I I α)
    (x : X) (y : Y) (h : ¬ (x ∈ Set.range r ∧ y ∈ Set.range c)) :
    replicateCut r c B x y = 0 := if_neg h

omit [Fintype X] in
private theorem replicate_rank (B : Matrix I I ℝ) :
    (replicateCut r c B).rank ≤ B.rank := by
  let L : Matrix X I ℝ := Matrix.of fun x i =>
    if x ∈ Set.range r then (1 : Matrix I I ℝ) (Function.invFun r x).2 i else 0
  let P : Matrix I Y ℝ := Matrix.of fun j y =>
    if y ∈ Set.range c then (1 : Matrix I I ℝ) j (Function.invFun c y).2 else 0
  have hf : replicateCut r c B = L * B * P := by
    ext x y
    by_cases hx : x ∈ Set.range r <;> by_cases hy : y ∈ Set.range c <;>
      simp only [L,P,replicateCut,Matrix.mul_apply,Matrix.of_apply,hx,hy] <;>
      simp [Matrix.one_apply]
  rw [hf]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [DecidableEq I] in
private theorem replicate_energy (B : Matrix I I ℝ) :
    (∑ x, ∑ y, (replicateCut r c B x y)^2) =
      (Fintype.card U:ℝ) * Fintype.card V * (∑ i, ∑ j, B i j ^ 2) := by
  let E := replicateCut r c B
  have he : (∑ x, ∑ y, E x y ^ 2) = ∑ p : U × I, ∑ q : V × I, E (r p) (c q) ^ 2 := by
    symm
    refine Fintype.sum_of_injective r r.injective _ _ ?_ ?_
    · intro x hx
      exact Finset.sum_eq_zero fun y _ => by
        rw [show E x y = 0 from replicate_zero r c B x y (fun h => hx h.1)]
        norm_num
    · intro p
      refine Fintype.sum_of_injective c c.injective _ _ ?_ (fun _ => rfl)
      intro y hy
      rw [show E (r p) y = 0 from replicate_zero r c B _ y (fun h => hy h.2)]
      norm_num
  rw [he]
  simp only [Fintype.sum_prod_type,E,replicate_at,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Relative Frobenius feasibility is invariant under repeated identity
blocks and zero padding, with the denominator and the rank budget fixed. -/
theorem identity_blocks_feasible (T : Matrix X Y ℝ)
    (hblock : ∀ a b i j, T (r (a,i)) (c (b,j)) = (1 : Matrix I I ℝ) i j)
    (hzero : ∀ x y, x ∉ Set.range r ∨ y ∉ Set.range c → T x y = 0) :
    CutFeasible T m R d ε ↔ CutFeasible (1 : Matrix I I ℝ) m R d ε := by
  constructor
  · rintro ⟨hd,A,G,Z,E,hz,ha,h,hE⟩
    rw [identity_blocks_energy r c T hblock hzero] at hE
    obtain ⟨a,b,hb⟩ := exists_low_error_block r c E hE
    let p (i : I) := r (a,i)
    let q (j : I) := c (b,j)
    refine ⟨hd,A.submatrix p q,G.submatrix p q,Z.submatrix p q,E.submatrix p q,
      (rank_selection_le Z p q).trans hz,fun i j => ha _ _, fun i j =>
        (h _ _).trans (hblock a b i j), ?_⟩
    rw [identity_energy]
    exact hb
  · rintro ⟨hd,A,G,Z,E,hz,ha,h,hE⟩
    refine ⟨hd,replicateCut r c A,replicateCut r c G,replicateCut r c Z,
      replicateCut r c E,(replicate_rank r c Z).trans hz,?_,?_,?_⟩
    · intro x y
      simp only [replicateCut,Matrix.of_apply,ha]
      split <;> simp
    · intro x y
      by_cases hx : x ∈ Set.range r ∧ y ∈ Set.range c
      · obtain ⟨⟨⟨a,i⟩,rfl⟩,⟨⟨b,j⟩,rfl⟩⟩ := hx
        simp only [replicate_at,h,hblock]
      · rw [replicate_zero r c _ _ _ hx,replicate_zero r c _ _ _ hx,
          replicate_zero r c _ _ _ hx,hzero x y (not_and_or.mp hx)]
        simp
    · rw [identity_energy] at hE
      rw [replicate_energy,identity_blocks_energy r c T hblock hzero]
      exact (mul_le_mul_of_nonneg_left hE (by positivity :
        0 ≤ (Fintype.card U:ℝ) * Fintype.card V)).trans_eq (by ring)

theorem identity_feasible_fin {N : ℕ} (h : Fintype.card I = N) :
    CutFeasible (1 : Matrix I I ℝ) m R d ε ↔
      CutFeasible (1 : Matrix (Fin N) (Fin N) ℝ) m R d ε := by
  let f : Unit × I ≃ Fin N := (Equiv.uniqueProd I Unit).trans (Fintype.equivFinOfCardEq h)
  symm
  apply identity_blocks_feasible f.toEmbedding f.toEmbedding
  · intro a b i j
    have : a = b := Subsingleton.elim _ _
    subst b
    simp [Matrix.one_apply]
  · intro x y hh
    exfalso
    exact hh.elim (fun hx => hx (f.surjective x)) (fun hy => hy (f.surjective y))

section Shared

variable {W J : Type*} [Fintype W] [Fintype J]
    (S : J → Finset W) (q : J → ℕ) (C : Finset W)

/-- The entire set of admissible denominators depends only on the number
of crossing assignments, even with inconsistent labels and repeated rows. -/
theorem shared_index_feasible (hpos : ∀ j, 0 < q j) :
    CutFeasible (sharedIndexCut S q C) m R d ε ↔
      CutFeasible (1 : Matrix (Fin (crossingDimension S q C)) (Fin (crossingDimension S q C)) ℝ)
        m R d ε := by
  letI : Nonempty (CrossingLabels S q C) := ⟨fun j => ⟨0,hpos j.val⟩⟩
  letI : Nonempty (LeftLabels S q C) := ⟨fun j => ⟨0,hpos j.val⟩⟩
  letI : Nonempty (RightLabels S q C) := ⟨fun j => ⟨0,hpos j.val⟩⟩
  exact (identity_blocks_feasible (sharedRowEmbedding S q C) (sharedColEmbedding S q C)
    _ (shared_index_identity_block S q C hpos) (shared_index_padding_zero S q C)).trans
      (identity_feasible_fin (crossing_labels_card S q C))

/-- Pointwise equality of feasible sets gives equality of both optima. -/
theorem shared_index_minimum (hpos : ∀ j, 0 < q j) (m R : ℕ) (ε : ℝ) (restrict : Bool) :
    cutMinimum (sharedIndexCut S q C) m R ε restrict =
      cutMinimum (1 : Matrix (Fin (crossingDimension S q C)) (Fin (crossingDimension S q C)) ℝ)
        m R ε restrict := by
  simp only [cutMinimum, shared_index_feasible S q C hpos]

end Shared
end
end TongWorld.ArithmeticCuts
