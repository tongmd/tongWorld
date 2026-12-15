import TongWorld.ArithmeticRobustRank

/-! # Identity blocks inside a shared-index flattening

Rows and columns are indexed by internal assignments and crossing labels.
Embeddings allow extra rows and columns for assignments that disagree on
repeated indices. The squared error is charged on the whole ambient matrix.
-/

namespace TongWorld.ArithmeticCuts

open Matrix
open scoped Classical BigOperators
noncomputable section

variable {I U V X Y : Type*} [Fintype I] [DecidableEq I]
  [Fintype U] [Fintype V] [Fintype X] [Fintype Y]

private theorem sum_embedding_eq {D Z : Type*} [Fintype D] [Fintype Z] (e : D ↪ Z)
    (f : Z → ℝ) (hz : ∀ z, z ∉ Set.range e → f z = 0) :
    (∑ z, f z) = ∑ i, f (e i) := by
  rw [← Finset.sum_image (f := f) e.injective.injOn]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun z _ h => hz z ?_)).symm
  rintro ⟨i, rfl⟩
  exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

private theorem sum_embedding_le {D Z : Type*} [Fintype D] [Fintype Z] (e : D ↪ Z)
    (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ i, f (e i)) ≤ ∑ z, f z := by
  rw [← Finset.sum_image (f := f) e.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hf z

/-- Each internal pair contributes precisely one identity block. -/
theorem identity_blocks_energy (r : U × I ↪ X) (c : V × I ↪ Y) (T : Matrix X Y ℝ)
    (hblock : ∀ a b i j, T (r (a,i)) (c (b,j)) = (1 : Matrix I I ℝ) i j)
    (hzero : ∀ x y, x ∉ Set.range r ∨ y ∉ Set.range c → T x y = 0) :
    (∑ x, ∑ y, (T x y)^2) = (Fintype.card U : ℝ) * Fintype.card V * Fintype.card I := by
  have he : (∑ x, ∑ y, (T x y)^2) = ∑ p : U × I, ∑ q : V × I, (T (r p) (c q))^2 := by
    rw [sum_embedding_eq r (fun x => ∑ y, (T x y)^2) (by
      intro x hx
      exact Finset.sum_eq_zero fun y _ => by rw [hzero x y (.inl hx)]; norm_num)]
    refine Finset.sum_congr rfl fun p _ => sum_embedding_eq c _ ?_
    intro y hy
    rw [hzero _ y (.inr hy)]
    norm_num
  rw [he]
  simp only [Fintype.sum_prod_type, hblock]
  have hrow (i : I) : (∑ j, ((1 : Matrix I I ℝ) i j)^2) = 1 := by
    simp [Matrix.one_apply, ite_pow]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

variable [Nonempty U] [Nonempty V]

omit [DecidableEq I] in
/-- Summing the squared errors on disjoint embedded blocks gives an upper bound
even when inconsistent rows or columns have nonzero errors. -/
theorem exists_low_error_block (r : U × I ↪ X) (c : V × I ↪ Y)
    (E : Matrix X Y ℝ) {ε : ℝ}
    (hE : (∑ x, ∑ y, (E x y)^2) ≤
      ε^2 * ((Fintype.card U : ℝ) * Fintype.card V * Fintype.card I)) :
    ∃ a b, (∑ i, ∑ j, (E (r (a,i)) (c (b,j)))^2) ≤ ε^2 * Fintype.card I := by
  let e (p : U × V) := ∑ i, ∑ j, (E (r (p.1,i)) (c (p.2,j)))^2
  have he : (∑ p, e p) ≤ ∑ x, ∑ y, (E x y)^2 := by
    calc
      _ = ∑ p : U × I, ∑ q : V × I, (E (r p) (c q))^2 := by
        simp only [Fintype.sum_prod_type, e]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ _ := by
        refine le_trans ?_ (sum_embedding_le r (fun x => ∑ y, (E x y)^2)
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
        exact Finset.sum_le_sum fun p _ =>
          sum_embedding_le c (fun y => (E (r p) y)^2) (fun _ => sq_nonneg _)
  by_contra! hall
  have hlt : (∑ _p : U × V, ε^2 * (Fintype.card I : ℝ)) < ∑ p, e p :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => hall p.1 p.2
  apply (not_lt_of_ge (he.trans hE))
  exact lt_of_eq_of_lt (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    nsmul_eq_mul, Nat.cast_mul]; ring) hlt

/-- An embedded identity gives the lower bound. Factoring through the crossing
labels gives the reverse bound, including all padded zero rows and columns. -/
theorem identity_blocks_rank (r : U × I ↪ X) (c : V × I ↪ Y) (T : Matrix X Y ℝ)
    (hblock : ∀ a b i j, T (r (a,i)) (c (b,j)) = (1 : Matrix I I ℝ) i j)
    (hzero : ∀ x y, x ∉ Set.range r ∨ y ∉ Set.range c → T x y = 0) :
    T.rank = Fintype.card I := by
  obtain ⟨a₀⟩ := ‹Nonempty U›
  obtain ⟨b₀⟩ := ‹Nonempty V›
  have hminor : T.submatrix (fun i => r (a₀,i)) (fun j => c (b₀,j)) = 1 :=
    Matrix.ext (fun i j => hblock _ _ i j)
  refine le_antisymm ?_ ?_
  · let L : Matrix X I ℝ := Matrix.of (fun x i => T x (c (b₀,i)))
    let R : Matrix I Y ℝ := Matrix.of (fun i y => T (r (a₀,i)) y)
    have hfac : T = L * R := by
      ext x y
      rw [Matrix.mul_apply]
      by_cases hx : x ∈ Set.range r
      · by_cases hy : y ∈ Set.range c
        · obtain ⟨⟨a,i⟩, rfl⟩ := hx
          obtain ⟨⟨b,j⟩, rfl⟩ := hy
          simp [L, R, hblock, Matrix.one_apply]
        · rw [hzero x y (.inr hy)]
          exact (Finset.sum_eq_zero fun i _ => by simp [R, hzero _ y (.inr hy)]).symm
      · rw [hzero x y (.inl hx)]
        exact (Finset.sum_eq_zero fun i _ => by simp [L, hzero x _ (.inl hx)]).symm
    rw [hfac]
    exact (rank_mul_le_left L R).trans L.rank_le_card_width
  · have h := rank_selection_le T (fun i => r (a₀,i)) (fun j => c (b₀,j))
    rwa [hminor, Matrix.rank_one] at h

/-- Transfer any square-block rank estimate to the ambient numerator matrix.
No assumption about the perturbation outside the selected blocks is needed. -/
theorem block_rank_transfer (r : U × I ↪ X) (c : V × I ↪ Y) {m d : ℕ}
    (A G : Matrix X Y ℤ) (E : Matrix X Y ℝ)
    (h : ∀ a b i j, (A (r (a,i)) (c (b,j)) : ℝ) / d +
      (m : ℝ) * G (r (a,i)) (c (b,j)) + E (r (a,i)) (c (b,j)) = (1 : Matrix I I ℝ) i j)
    {ε : ℝ} (hE : (∑ x, ∑ y, (E x y)^2) ≤
      ε^2 * ((Fintype.card U : ℝ) * Fintype.card V * Fintype.card I))
    {L : ℝ} (hsquare : ∀ (A₀ G₀ : Matrix I I ℤ) (E₀ : Matrix I I ℝ),
      (∀ i j, (A₀ i j : ℝ) / d + (m : ℝ) * G₀ i j + E₀ i j = (1 : Matrix I I ℝ) i j) →
      (∑ i, ∑ j, (E₀ i j)^2) ≤ ε^2 * Fintype.card I →
      L ≤ (((Int.castRingHom ℝ).mapMatrix A₀).rank : ℝ)) :
    L ≤ ((A.map (Int.castRingHom ℝ)).rank : ℝ) := by
  obtain ⟨a,b,he⟩ := exists_low_error_block r c E hE
  let p (i : I) := r (a,i)
  let q (j : I) := c (b,j)
  refine (hsquare (A.submatrix p q) (G.submatrix p q) (E.submatrix p q) (h a b) he).trans ?_
  exact Nat.cast_le.mpr (rank_selection_le (A.map (Int.castRingHom ℝ)) p q)

/-- A rectangular matrix with numerator A, denominator d and modulus m. -/
theorem robust_block_rank (r : U × I ↪ X) (c : V × I ↪ Y) (T : Matrix X Y ℝ)
    (hblock : ∀ a b i j, T (r (a,i)) (c (b,j)) = (1 : Matrix I I ℝ) i j)
    (hzero : ∀ x y, x ∉ Set.range r ∨ y ∉ Set.range c → T x y = 0)
    {m d : ℕ} (hm : 1 < m) (hd : 0 < d)
    (A G : Matrix X Y ℤ) (E : Matrix X Y ℝ)
    (h : ∀ x y, (A x y : ℝ) / d + (m : ℝ) * G x y + E x y = T x y)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : ε < 1)
    (hE : (∑ x, ∑ y, (E x y)^2) ≤ ε^2 * ∑ x, ∑ y, (T x y)^2) :
    (1 - ε^2) * T.rank * (Real.log m - Real.log (1 + ε / Real.sqrt (1 - ε^2))) /
      (Real.log m + Real.log d) ≤ ((A.map (Int.castRingHom ℝ)).rank : ℝ) := by
  rw [identity_blocks_energy r c T hblock hzero] at hE
  rw [identity_blocks_rank r c T hblock hzero]
  exact block_rank_transfer r c (m := m) (d := d) A G E
    (fun a b i j => (h _ _).trans (hblock a b i j)) hE
    (fun A₀ G₀ E₀ h₀ he => robust_identity_rank hm hd A₀ G₀ E₀ h₀ hε hu he)

omit [DecidableEq I] in
private theorem numerator_rank_le {d : ℕ} (hd : 0 < d) (A : Matrix X Y ℤ) (Z : Matrix X Y ℝ)
    (h : ∀ x y, Z x y = (A x y : ℝ) / d) :
    (A.map (Int.castRingHom ℝ)).rank ≤ Z.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  have he : (A.map (Int.castRingHom ℝ)).row x = (d : ℝ) • Z.row x := by
    funext y
    change (A x y : ℝ) = (d : ℝ) * Z x y
    rw [h]
    field_simp
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))

/-- Rank under simultaneous Frobenius and divisible errors on a shared-index
flattening. The layout specifies all consistent row and column assignments.
Taking m = 2^q and d = 2^b gives the dyadic version, by change of log base. -/
theorem robust_flattening_rank (r : U × I ↪ X) (c : V × I ↪ Y)
    (T Z G E : Matrix X Y ℝ)
    (hblock : ∀ a b i j, T (r (a,i)) (c (b,j)) = (1 : Matrix I I ℝ) i j)
    (hzero : ∀ x y, x ∉ Set.range r ∨ y ∉ Set.range c → T x y = 0)
    (h : T = Z + G + E) {m d : ℕ} (hm : 1 < m) (hd : 0 < d)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / d)
    (hG : ∀ x y, ∃ g : ℤ, G x y = (m : ℝ) * g)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : ε < 1)
    (hE : (∑ x, ∑ y, (E x y)^2) ≤ ε^2 * ∑ x, ∑ y, (T x y)^2) :
    (1 - ε^2) * T.rank * (Real.log m - Real.log (1 + ε / Real.sqrt (1 - ε^2))) /
      (Real.log m + Real.log d) ≤ (Z.rank : ℝ) := by
  choose A hA using hZ
  choose D hD using hG
  refine (robust_block_rank r c T hblock hzero hm hd (Matrix.of A) (Matrix.of D)
    E ?_ hε hu hE).trans (Nat.cast_le.mpr (numerator_rank_le hd (Matrix.of A) Z hA))
  intro x y
  rw [h, Matrix.add_apply, Matrix.add_apply, hA, hD]
  rfl

end

end TongWorld.ArithmeticCuts
