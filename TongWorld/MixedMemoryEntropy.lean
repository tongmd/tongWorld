import TongWorld.MixedRetrieval

/-! # Entropy cost of exact retrieval from arbitrary mixed quantum encodings -/
namespace TongWorld
open scoped BigOperators Matrix ComplexOrder InnerProductSpace
noncomputable section
variable {D : Type*} [Fintype D] [DecidableEq D]

section EntropyBounds
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem unitaryDiagonalHom_posSemidef_iff (U : unitary (Matrix n n ℂ)) (d : n → ℝ) :
    (unitaryDiagonalHom U (fun i => (d i : ℂ))).PosSemidef ↔ ∀ i, 0 ≤ d i := by
  constructor
  · intro h
    have hd := h.conjTranspose_mul_mul_same (U : Matrix n n ℂ)
    have he : (star (U : Matrix n n ℂ) * unitaryDiagonalHom U (fun i => (d i : ℂ)) *
        (U : Matrix n n ℂ)) = Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [unitaryDiagonalHom_apply]
      simp only [← mul_assoc, unitary.coe_star_mul_self, one_mul]
      rw [mul_assoc, unitary.coe_star_mul_self, mul_one]
    change (star (U : Matrix n n ℂ) * unitaryDiagonalHom U (fun i => (d i : ℂ)) *
        (U : Matrix n n ℂ)).PosSemidef at hd
    rw [he] at hd
    have hh := Matrix.posSemidef_diagonal_iff.mp hd
    intro i
    exact Complex.zero_le_real.mp (hh i)
  · intro h
    rw [unitaryDiagonalHom_apply]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    exact Matrix.posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (h i))

/-- A positive matrix satisfying its actual quadratic contraction inequality
is bounded above by the identity. -/
theorem posSemidef_one_sub_of_sub_sq (S : Matrix n n ℂ) (hS : S.PosSemidef)
    (hpoly : (S - S^2).PosSemidef) : (1-S).PosSemidef := by
  let U := hS.1.eigenvectorUnitary
  let d : n → ℝ := hS.1.eigenvalues
  let dc : n → ℂ := fun i => (d i : ℂ)
  have hs : S = unitaryDiagonalHom U dc := by
    simpa only [unitaryDiagonalHom_apply,U,dc,d,Function.comp_def] using hS.1.spectral_theorem
  have hp : (unitaryDiagonalHom U (fun i => ((d i-d i^2 : ℝ) : ℂ))).PosSemidef := by
    have he : (fun i => ((d i-d i^2 : ℝ) : ℂ)) = dc-dc^2 := by
      ext i
      simp [dc]
    rw [he,map_sub,map_pow,← hs]
    exact hpoly
  have hd := (unitaryDiagonalHom_posSemidef_iff U _).mp hp
  have he : 1-S = unitaryDiagonalHom U (fun i => ((1-d i : ℝ) : ℂ)) := by
    have hf : (fun i => ((1-d i : ℝ) : ℂ)) = 1-dc := by ext i; simp [dc]
    rw [hf,map_sub,map_one,← hs]
  rw [he]
  apply (unitaryDiagonalHom_posSemidef_iff U _).mpr
  intro i
  have hnon := hS.eigenvalues_nonneg i
  change 0 ≤ d i at hnon
  have hquad := hd i
  nlinarith [sq_nonneg (d i-1)]

/-- Domination of a normalized density matrix by c times the identity yields
an entropy lower bound through its actual spectral decomposition. -/
theorem matrixEntropy_lower_of_scalar_bound (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (htr : A.trace = 1) (c : ℝ) (hc : 0 < c)
    (hbound : (c • (1 : Matrix n n ℂ)-A).PosSemidef) :
    Real.log (c⁻¹) ≤ matrixEntropy A := by
  let U := hA.1.eigenvectorUnitary
  let d : n → ℝ := hA.1.eigenvalues
  let dc : n → ℂ := fun i => (d i : ℂ)
  have hs : A = unitaryDiagonalHom U dc := by
    simpa only [unitaryDiagonalHom_apply,U,dc,d,Function.comp_def] using hA.1.spectral_theorem
  have hb : (unitaryDiagonalHom U (fun i => ((c-d i : ℝ) : ℂ))).PosSemidef := by
    have he : (fun i => ((c-d i : ℝ) : ℂ)) = c • (1 : n → ℂ)-dc := by
      ext i
      simp [dc,Complex.real_smul]
    rw [he,map_sub,map_smul,map_one,← hs]
    exact hbound
  have hcap := (unitaryDiagonalHom_posSemidef_iff U _).mp hb
  have hsum : ∑ i, d i = 1 := by
    rw [← hermitian_trace_real_eq_sum_eigenvalues A hA.1,htr]
    rfl
  have hpoint (i : n) : d i * (-Real.log c) ≤ Real.negMulLog (d i) := by
    have hn : 0 ≤ d i := hA.eigenvalues_nonneg i
    by_cases hz : d i = 0
    · simp [hz,Real.negMulLog]
    · have hl := Real.log_le_log (lt_of_le_of_ne hn (Ne.symm hz)) (by linarith [hcap i] : d i ≤ c)
      unfold Real.negMulLog
      nlinarith [mul_le_mul_of_nonneg_left hl hn]
  rw [matrixEntropy_spectral A hA.1,Real.log_inv]
  calc
    -Real.log c = (∑ i, d i)*(-Real.log c) := by rw [hsum,one_mul]
    _ = ∑ i, d i*(-Real.log c) := Finset.sum_mul _ _ _
    _ ≤ ∑ i, Real.negMulLog (d i) := Finset.sum_le_sum (fun i _ => hpoint i)

end EntropyBounds


def spectralVector (A : Matrix D D ℂ) (hA : A.IsHermitian) (k : D) : D → ℂ :=
  fun i => hA.eigenvectorUnitary i k

theorem density_eigenvalue_le_one (A : Matrix D D ℂ) (hA : A.PosSemidef)
    (htr : A.trace = 1) (k : D) : hA.1.eigenvalues k ≤ 1 := by
  have hs : ∑ j, hA.1.eigenvalues j = 1 := by
    rw [← hermitian_trace_real_eq_sum_eigenvalues A hA.1,htr]
    rfl
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ k)

theorem matrix_spectral_dyads (A : Matrix D D ℂ) (hA : A.IsHermitian) :
    A = ∑ k, (hA.eigenvalues k : ℂ) • dyad (spectralVector A hA k) (spectralVector A hA k) := by
  conv_lhs => rw [hA.spectral_theorem]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,dyad,Matrix.vecMulVec_apply,Pi.star_apply,spectralVector,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro k _
  change hA.eigenvectorUnitary i k * (hA.eigenvalues k : ℂ) * star (hA.eigenvectorUnitary j k) =
    (hA.eigenvalues k : ℂ) * (hA.eigenvectorUnitary i k * star (hA.eigenvectorUnitary j k))
  ring

theorem positive_spectral_component_zero (ρ A : Matrix D D ℂ) (hρ : ρ.PosSemidef)
    (hA : A.PosSemidef) (k : D) (hk : 0 < hρ.1.eigenvalues k)
    (hz : (A*ρ).trace.re = 0) :
    (effectForm A (spectralVector ρ hρ.1 k) (spectralVector ρ hρ.1 k)).re = 0 := by
  have hnon (j : D) : 0 ≤ (effectForm A (spectralVector ρ hρ.1 j) (spectralVector ρ hρ.1 j)).re :=
    hA.re_dotProduct_nonneg _
  rw [effect_trace_spectral A ρ hρ.1] at hz
  have hle := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => mul_nonneg (hρ.eigenvalues_nonneg j) (hnon j)) (Finset.mem_univ k)
  change hρ.1.eigenvalues k * (effectForm A (spectralVector ρ hρ.1 k)
    (spectralVector ρ hρ.1 k)).re ≤ ∑ j, hρ.1.eigenvalues j *
      (effectForm A (spectralVector ρ hρ.1 j) (spectralVector ρ hρ.1 j)).re at hle
  change (∑ j, hρ.1.eigenvalues j * (effectForm A (spectralVector ρ hρ.1 j)
    (spectralVector ρ hρ.1 j)).re) = 0 at hz
  rw [hz] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle hk) (hnon k)

theorem positive_spectral_component_exact (n : ℕ) (ρ : Matrix D D ℂ)
    (hρ : ρ.PosSemidef) (x : Fin n → Bool) (E : Fin n → Bool → Matrix D D ℂ)
    (hpos : ∀ i b, (E i b).PosSemidef) (hsum : ∀ i, ∑ b, E i b = 1)
    (hexact : ∀ i b, ((E i b)*ρ).trace.re = if x i = b then 1 else 0)
    (k : D) (hk : 0 < hρ.1.eigenvalues k) (i : Fin n) (b : Bool) :
    (effectForm (E i b) (spectralVector ρ hρ.1 k) (spectralVector ρ hρ.1 k)).re =
      if x i = b then 1 else 0 := by
  have hwrong (c : Bool) (hc : x i ≠ c) :
      (effectForm (E i c) (spectralVector ρ hρ.1 k) (spectralVector ρ hρ.1 k)).re = 0 :=
    positive_spectral_component_zero ρ (E i c) hρ (hpos i c) k hk (by rw [hexact,if_neg hc])
  by_cases hb : x i = b
  · rw [if_pos hb]
    have hp := (povm_probabilities (E i) (hpos i) (hsum i) (spectralVector ρ hρ.1 k)
      (spectral_column_unit ρ hρ.1 k)).2
    have he (c : Bool) : (effectForm (E i c) (spectralVector ρ hρ.1 k) (spectralVector ρ hρ.1 k)).re =
        if c=b then (effectForm (E i b) (spectralVector ρ hρ.1 k) (spectralVector ρ hρ.1 k)).re else 0 := by
      by_cases hc : c=b
      · subst c; simp
      · rw [if_neg hc]
        exact hwrong c (fun h => hc (h.symm.trans hb))
    have hr : (∑ c : Bool, (effectForm (E i c) (spectralVector ρ hρ.1 k) (spectralVector ρ hρ.1 k)).re) =
        (effectForm (E i b) (spectralVector ρ hρ.1 k) (spectralVector ρ hρ.1 k)).re := by
      calc
        _ = ∑ c : Bool, if c=b then (effectForm (E i b)
              (spectralVector ρ hρ.1 k) (spectralVector ρ hρ.1 k)).re else 0 :=
          Finset.sum_congr rfl (fun c _ => he c)
        _ = _ := by simp
    rw [hr] at hp
    exact hp
  · rw [if_neg hb]
    exact hwrong b hb

theorem distinct_exact_vectors_orthogonal (n : ℕ) (x y : Fin n → Bool) (hxy : x ≠ y)
    (u v : D → ℂ) (E : Fin n → Bool → Matrix D D ℂ)
    (hpos : ∀ i b, (E i b).PosSemidef) (hsum : ∀ i, ∑ b, E i b = 1)
    (hu : ∀ i b, (effectForm (E i b) u u).re = if x i = b then 1 else 0)
    (hv : ∀ i b, (effectForm (E i b) v v).re = if y i = b then 1 else 0) :
    dotProduct (star u) v = 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    apply hxy
    funext i
    exact not_ne_iff.mp (not_exists.mp h i)
  have h := povm_overlap_bound (E i) (hpos i) (hsum i) u v
  have hz (b : Bool) : Real.sqrt ((effectForm (E i b) u u).re * (effectForm (E i b) v v).re) = 0 := by
    rw [hu,hv]
    by_cases hx : x i = b
    · have hy : y i ≠ b := fun hy => hi (hx.trans hy.symm)
      simp [hx,hy]
    · simp [hx]
  simp_rw [hz] at h
  simp only [Finset.sum_const_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

theorem exact_density_cross_mul_zero (n : ℕ)
    (ρ : (Fin n → Bool) → Matrix D D ℂ) (E : Fin n → Bool → Matrix D D ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef)
    (hpos : ∀ i b, (E i b).PosSemidef) (hsum : ∀ i, ∑ b, E i b = 1)
    (hexact : ∀ x i b, ((E i b)*(ρ x)).trace.re = if x i = b then 1 else 0)
    (x y : Fin n → Bool) (hxy : x ≠ y) : ρ x * ρ y = 0 := by
  have ho (k l : D) (hk : 0 < (hρ x).1.eigenvalues k) (hl : 0 < (hρ y).1.eigenvalues l) :
      dotProduct (star (spectralVector (ρ x) (hρ x).1 k)) (spectralVector (ρ y) (hρ y).1 l) = 0 :=
    distinct_exact_vectors_orthogonal n x y hxy _ _ E hpos hsum
      (positive_spectral_component_exact n (ρ x) (hρ x) x E hpos hsum (hexact x) k hk)
      (positive_spectral_component_exact n (ρ y) (hρ y) y E hpos hsum (hexact y) l hl)
  rw [matrix_spectral_dyads (ρ x) (hρ x).1,matrix_spectral_dyads (ρ y) (hρ y).1]
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hk : (hρ x).1.eigenvalues k = 0
  · simp [hk]
  by_cases hl : (hρ y).1.eigenvalues l = 0
  · simp [hl]
  rw [smul_mul_assoc,mul_smul_comm,dyad_mul,ho k l
    (lt_of_le_of_ne ((hρ x).eigenvalues_nonneg k) (Ne.symm hk))
    (lt_of_le_of_ne ((hρ y).eigenvalues_nonneg l) (Ne.symm hl))]
  simp


private theorem matrix_posSemidef_real_smul (A : Matrix D D ℂ) (hA : A.PosSemidef)
    (c : ℝ) (hc : 0 ≤ c) : (c • A).PosSemidef := by
  refine ⟨?_,fun v => ?_⟩
  · unfold Matrix.IsHermitian
    simp [Matrix.conjTranspose_smul,hA.1.eq]
  · rw [Matrix.smul_mulVec_assoc,dotProduct_smul]
    exact smul_nonneg hc (hA.2 v)

private theorem matrix_posSemidef_sum {ι : Type*} [Fintype ι]
    (A : ι → Matrix D D ℂ) (hA : ∀ i, (A i).PosSemidef) : (∑ i, A i).PosSemidef := by
  classical
  have hs (s : Finset ι) : (∑ i ∈ s, A i).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix D D ℂ).PosSemidef)
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hA i).add ih
  exact hs Finset.univ

theorem density_sub_square_posSemidef (A : Matrix D D ℂ) (hA : A.PosSemidef)
    (htr : A.trace = 1) : (A-A^2).PosSemidef := by
  let U := hA.1.eigenvectorUnitary
  let d : D → ℝ := hA.1.eigenvalues
  let dc : D → ℂ := fun i => (d i : ℂ)
  have hs : A = unitaryDiagonalHom U dc := by
    simpa only [unitaryDiagonalHom_apply,U,dc,d,Function.comp_def] using hA.1.spectral_theorem
  have he : (fun i => ((d i-d i^2 : ℝ) : ℂ)) = dc-dc^2 := by ext i; simp [dc]
  have hp : (unitaryDiagonalHom U (fun i => ((d i-d i^2 : ℝ) : ℂ))).PosSemidef := by
    apply (unitaryDiagonalHom_posSemidef_iff U _).mpr
    intro i
    have hl : 0 ≤ d i := hA.eigenvalues_nonneg i
    have hu : d i ≤ 1 := density_eigenvalue_le_one A hA htr i
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
  rwa [he,map_sub,map_pow,← hs] at hp

def uniformMixedEncoding (n : ℕ) (ρ : (Fin n → Bool) → Matrix D D ℂ) : Matrix D D ℂ :=
  ((2 : ℝ)^n)⁻¹ • ∑ x, ρ x

/-- Exact requested-bit retrieval forces the supports of the original density
matrices to be orthogonal. Their sum is therefore bounded by the identity. -/
theorem exact_density_sum_bound (n : ℕ)
    (ρ : (Fin n → Bool) → Matrix D D ℂ) (E : Fin n → Bool → Matrix D D ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (htr : ∀ x, (ρ x).trace = 1)
    (hpos : ∀ i b, (E i b).PosSemidef) (hsum : ∀ i, ∑ b, E i b = 1)
    (hexact : ∀ x i b, ((E i b)*(ρ x)).trace.re = if x i = b then 1 else 0) :
    (1-∑ x, ρ x).PosSemidef := by
  classical
  have hsquare : (∑ x, ρ x)^2 = ∑ x, (ρ x)^2 := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    calc
      _ = ρ x*ρ x := by
        apply Finset.sum_eq_single x
        · intro y _ hy
          exact exact_density_cross_mul_zero n ρ E hρ hpos hsum hexact x y (Ne.symm hy)
        · simp
      _ = (ρ x)^2 := (pow_two _).symm
  apply posSemidef_one_sub_of_sub_sq _ (matrix_posSemidef_sum ρ hρ)
  rw [hsquare,← Finset.sum_sub_distrib]
  exact matrix_posSemidef_sum _ (fun x => density_sub_square_posSemidef (ρ x) (hρ x) (htr x))

theorem uniformMixedEncoding_positive (n : ℕ) (ρ : (Fin n → Bool) → Matrix D D ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) : (uniformMixedEncoding n ρ).PosSemidef :=
  matrix_posSemidef_real_smul _ (matrix_posSemidef_sum ρ hρ) _ (by positivity)

theorem uniformMixedEncoding_trace (n : ℕ) (ρ : (Fin n → Bool) → Matrix D D ℂ)
    (htr : ∀ x, (ρ x).trace = 1) : (uniformMixedEncoding n ρ).trace = 1 := by
  have hs : (∑ x, ρ x).trace = (((2 : ℝ)^n : ℝ) : ℂ) := by
    simp [Matrix.trace_sum,htr,Fintype.card_fun]
  rw [uniformMixedEncoding,Matrix.trace_smul,hs]
  simp [Complex.real_smul]

/-- The original uniformly averaged mixed encoding has at least n bits of
von Neumann entropy. Neither pure replacement states nor an eigenvalue cap
are assumed in this conclusion. -/
theorem exact_mixed_memory_entropy_bound (n : ℕ)
    (ρ : (Fin n → Bool) → Matrix D D ℂ) (E : Fin n → Bool → Matrix D D ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (htr : ∀ x, (ρ x).trace = 1)
    (hpos : ∀ i b, (E i b).PosSemidef) (hsum : ∀ i, ∑ b, E i b = 1)
    (hexact : ∀ x i b, ((E i b)*(ρ x)).trace.re = if x i = b then 1 else 0) :
    (n : ℝ)*Real.log 2 ≤ matrixEntropy (uniformMixedEncoding n ρ) := by
  have hb := matrix_posSemidef_real_smul _ (exact_density_sum_bound n ρ E hρ htr hpos hsum hexact)
    (((2 : ℝ)^n)⁻¹) (by positivity)
  have hb' : ((((2 : ℝ)^n)⁻¹) • (1 : Matrix D D ℂ)-uniformMixedEncoding n ρ).PosSemidef := by
    simpa [uniformMixedEncoding,smul_sub] using hb
  have he := matrixEntropy_lower_of_scalar_bound _ (uniformMixedEncoding_positive n ρ hρ)
    (uniformMixedEncoding_trace n ρ htr) (((2 : ℝ)^n)⁻¹) (by positivity) hb'
  simpa only [inv_inv,Real.log_pow] using he

theorem exact_mixed_memory_entropy_bits (n : ℕ)
    (ρ : (Fin n → Bool) → Matrix D D ℂ) (E : Fin n → Bool → Matrix D D ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (htr : ∀ x, (ρ x).trace = 1)
    (hpos : ∀ i b, (E i b).PosSemidef) (hsum : ∀ i, ∑ b, E i b = 1)
    (hexact : ∀ x i b, ((E i b)*(ρ x)).trace.re = if x i = b then 1 else 0) :
    (n : ℝ) ≤ matrixEntropy (uniformMixedEncoding n ρ)/Real.log 2 := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  exact exact_mixed_memory_entropy_bound n ρ E hρ htr hpos hsum hexact

end
end TongWorld
