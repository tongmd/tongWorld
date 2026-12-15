import TongWorld.CyclicRadix

/-!
# Low-rank identity approximations from a cyclic product

A cyclic witness at size L gives an identity approximation in any dimension
N ≤ R L with rank at most R, without changing its denominator. Averaging
the slice and the cyclic origin controls the cost of incomplete blocks.
-/

namespace TongWorld.ArithmeticCuts
noncomputable section

variable {N R L m d : ℕ} {ε : ℝ}

/-- A single shift controls all the requested rows, allowing repeated rows
and arbitrary patterns of missing entries in the last block. -/
private theorem block_good_shift [NeZero L] (row : Fin N → Fin L)
    (E : Matrix (Fin L) (Fin L) ℝ)
    (hE : (∑ i, ∑ k, (E i k)^2) ≤ ε^2 * (L:ℝ)) :
    ∃ t : Fin L, (∑ i, ∑ k, E (row i + t) k ^ 2) ≤ ε^2 * (N:ℝ) := by
  by_contra! hn
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => hn t
  have hp (i : Fin N) : (∑ t, ∑ k, E (row i + t) k ^ 2) =
      ∑ x, ∑ k, E x k ^ 2 :=
    Equiv.sum_comp (Equiv.addLeft (row i)) (fun x => ∑ k, E x k ^ 2)
  rw [Finset.sum_comm (f := fun t i => ∑ k, E (row i + t) k ^ 2)] at hh
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α := ℝ) N)]

/-- Deleting columns from one block only decreases its squared error. -/
private theorem block_row_energy (e : Fin N ↪ Fin R × Fin L)
    (b : Fin R) (σ : Equiv.Perm (Fin L)) (v : Fin L → ℝ) :
    (∑ k, (if b = (e k).1 then v (σ (e k).2) else 0)^2) ≤ ∑ y, v y ^ 2 := by
  let f (p : Fin R × Fin L) := (if b = p.1 then v (σ p.2) else 0)^2
  change (∑ k, f (e k)) ≤ _
  rw [← Finset.sum_image (f := f) e.injective.injOn]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun p _ _ => (sq_nonneg _ : 0 ≤ f p))) ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simpa only [f, if_true] using (Equiv.sum_comp σ (fun y => v y ^ 2)).le
  · intro x _ hx
    simp [f, Ne.symm hx]
  · simp

/-- Any rank-one approximation to the identity at size L can be reused in
R blocks. Restricting to N ≤ R L coordinates preserves the same relative
error tolerance and the same denominator. -/
theorem block_radix_transfer {N R L m d : ℕ} {ε : ℝ}
    (hL : 0 < L) (hsize : N ≤ R * L) (u v : Fin L → ℝ)
    (A G : Matrix (Fin L) (Fin L) ℤ) (E : Matrix (Fin L) (Fin L) ℝ)
    (ha : ∀ i k, u i * v k = (A i k : ℝ) / d)
    (h : ∀ i k, u i * v k + (m:ℝ) * G i k + E i k = (1 : Matrix (Fin L) (Fin L) ℝ) i k)
    (hE : (∑ i, ∑ k, (E i k)^2) ≤ ε^2 * (L:ℝ)) :
    ∃ (A G : Matrix (Fin N) (Fin N) ℤ) (Z E : Matrix (Fin N) (Fin N) ℝ),
      Z.rank ≤ R ∧ (∀ i k, Z i k = (A i k : ℝ) / d) ∧
      (∀ i k, Z i k + (m:ℝ) * G i k + E i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k) ∧
      (∑ i, ∑ k, (E i k)^2) ≤ ε^2 * (N:ℝ) := by
  letI : NeZero L := ⟨hL.ne'⟩
  obtain ⟨e⟩ : Nonempty (Fin N ↪ Fin R × Fin L) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  obtain ⟨t,hrow⟩ := block_good_shift (fun i => (e i).2) E hE
  let σ := Equiv.addRight t
  let x (i : Fin N) := σ (e i).2
  let U : Matrix (Fin N) (Fin R) ℝ :=
    Matrix.of fun i r => if (e i).1 = r then u (x i) else 0
  let V : Matrix (Fin R) (Fin N) ℝ :=
    Matrix.of fun r k => if r = (e k).1 then v (x k) else 0
  have hZ (i k : Fin N) : (U * V) i k =
      if (e i).1 = (e k).1 then u (x i) * v (x k) else 0 := by
    simp [Matrix.mul_apply, U, V, ite_mul, mul_ite]
  refine ⟨Matrix.of (fun i k => if (e i).1 = (e k).1 then A (x i) (x k) else 0),
    Matrix.of (fun i k => if (e i).1 = (e k).1 then G (x i) (x k) else 0),
    U * V, Matrix.of (fun i k => if (e i).1 = (e k).1 then E (x i) (x k) else 0),
    ?_, ?_, ?_, ?_⟩
  · simpa using (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width _)
  · intro i k
    by_cases hik : (e i).1 = (e k).1 <;> simp [hZ, hik, ha]
  · intro i k
    by_cases hik : (e i).1 = (e k).1
    · have hiff : x i = x k ↔ i = k := by
        change σ (e i).2 = σ (e k).2 ↔ i = k
        exact ⟨fun h' => e.injective (Prod.ext hik (σ.injective h')), fun h' => by rw [h']⟩
      simp only [Matrix.of_apply, Matrix.one_apply, hZ, if_pos hik, h, hiff]
    · have hne : i ≠ k := fun h' => hik (by rw [h'])
      simp [hZ, hik, Matrix.one_apply, hne]
  · exact (Finset.sum_le_sum fun i _ =>
      block_row_energy e (e i).1 σ (E (x i))).trans hrow

/-- Compress the cyclic witness along a rank-R cut. The restriction of R
diagonal blocks works for every N up to their combined size. -/
theorem block_radix_of_cyclic (hL : 0 < L) (hsize : N ≤ R * L)
    (hf : CyclicFeasible L m d ε) :
    ∃ (A G : Matrix (Fin N) (Fin N) ℤ) (Z E : Matrix (Fin N) (Fin N) ℝ),
      Z.rank ≤ R ∧ (∀ i k, Z i k = (A i k : ℝ) / d) ∧
      (∀ i k, Z i k + (m:ℝ) * G i k + E i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k) ∧
      (∑ i, ∑ k, (E i k)^2) ≤ ε^2 * (N:ℝ) := by
  letI : NeZero L := ⟨hL.ne'⟩
  obtain ⟨_,a,b,c,A,G,E,ha,h,hE⟩ := hf
  obtain ⟨j,hj⟩ : ∃ j, (∑ i, ∑ k, E i j k ^ 2) ≤ ε^2 * (L:ℝ) := by
    by_contra! hn
    have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hn j
    rw [Finset.sum_comm (f := fun i j => ∑ k, E i j k ^ 2)] at hE
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    linarith
  let σ := Equiv.addRight j
  refine block_radix_transfer hL hsize (fun i => a i * b j) (fun k => c (σ k))
    (Matrix.of fun i k => A i j (σ k)) (Matrix.of fun i k => G i j (σ k))
    (Matrix.of fun i k => E i j (σ k)) (fun i k => ha i j (σ k)) ?_ ?_
  · intro i k
    have hiff : cyclicDecoder i j = σ k ↔ i = k := σ.injective.eq_iff
    simpa only [Matrix.of_apply, Matrix.one_apply, hiff] using h i j (σ k)
  · exact (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun k => E i j k ^ 2)).le.trans hj

/-- The logarithmic cost of an approximation to the identity with a prescribed
real rank is at most the block length times the logarithmic radix bound. -/
theorem block_radix_upper {N R m : ℕ} {ε : ℝ}
    (hN : 0 < N) (hR : 0 < R) (hm : 2 ≤ m) (he : 0 < ε) :
    ∃ (d : ℕ) (A G : Matrix (Fin N) (Fin N) ℤ) (Z E : Matrix (Fin N) (Fin N) ℝ),
      0 < d ∧ Nat.Coprime d m ∧ Z.rank ≤ R ∧ (∀ i k, Z i k = (A i k : ℝ) / d) ∧
      (∀ i k, Z i k + (m:ℝ) * G i k + E i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k) ∧
      (∑ i, ∑ k, (E i k)^2) ≤ ε^2 * (N:ℝ) ∧
      Real.log d ≤ (⌈(N:ℝ)/R⌉₊:ℝ) * (Real.log (max (m:ℝ) ε⁻¹) + Real.log 3) := by
  let L := ⌈(N:ℝ)/R⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hsize : N ≤ R * L := by
    have h : (N:ℝ) / R ≤ L := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity : (0:ℝ) < R), mul_comm] at h
    exact_mod_cast h
  obtain ⟨⟨hf,hc⟩,hlog⟩ := cyclic_radix_spec hL hm he true
  obtain ⟨A,G,Z,E,hz,ha,h,hE⟩ := block_radix_of_cyclic hL hsize hf
  exact ⟨_,A,G,Z,E,hf.1,hc rfl,hz,ha,h,hE,hlog⟩

end
end TongWorld.ArithmeticCuts
