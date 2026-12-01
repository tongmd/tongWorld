import Mathlib

/-! # Rank-penalized least-squares approximation
The argument is for actual linear maps and their ranges. Squared Hilbert--Schmidt
error is basis independent; in standard Euclidean coordinates it is exactly
the sum of squared matrix entries (the squared Frobenius norm). -/
namespace TongWorld.RankApproximation
open scoped BigOperators
open LinearMap
variable {E F I J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype I] [Fintype J]

noncomputable def squaredError (b : OrthonormalBasis I ℝ E) (T : E →ₗ[ℝ] F) : ℝ :=
  ∑ i, ‖T (b i)‖ ^ 2

theorem squaredError_adjoint (b : OrthonormalBasis I ℝ E)
    (c : OrthonormalBasis J ℝ F) (T : E →ₗ[ℝ] F) :
    squaredError b T = squaredError c (adjoint T) := by
  unfold squaredError
  calc
    _ = ∑ i, ∑ j, ‖@Inner.inner ℝ _ _ (c j) (T (b i))‖ ^ 2 := by
      simp_rw [c.sum_sq_norm_inner]
    _ = ∑ j, ∑ i, ‖@Inner.inner ℝ _ _ (b i) (adjoint T (c j))‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [adjoint_inner_right, real_inner_comm]
    _ = _ := by simp_rw [b.sum_sq_norm_inner]

theorem squaredError_basis_independent {K : Type*} [Fintype K]
    (b : OrthonormalBasis I ℝ E) (c : OrthonormalBasis K ℝ E)
    (T : E →ₗ[ℝ] F) : squaredError b T = squaredError c T := by
  let d := stdOrthonormalBasis ℝ F
  rw [squaredError_adjoint b d, squaredError_adjoint c d]

theorem squaredError_eq_zero_iff (b : OrthonormalBasis I ℝ E) (T : E →ₗ[ℝ] F) :
    squaredError b T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have hz (i : I) : ‖T (b i)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖T (b j)‖)).mp h i
        (Finset.mem_univ i)
    apply b.toBasis.ext
    intro i
    simpa using norm_eq_zero.mp (pow_eq_zero (hz i))
  · rintro rfl
    simp [squaredError]

theorem zero_penalty_optimizer (T B : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E)
    (hopt : ∀ A : E →ₗ[ℝ] F, squaredError b (T - B) ≤ squaredError b (T - A)) :
    B = T := by
  have hu := hopt T
  have h0 : squaredError b (T - B) = 0 := by
    apply le_antisymm
    · simpa [squaredError] using hu
    · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  exact (sub_eq_zero.mp ((squaredError_eq_zero_iff b _).mp h0)).symm

noncomputable def projection (K : Submodule ℝ E) : E →ₗ[ℝ] E :=
  K.subtype.comp K.orthogonalProjection.toLinearMap

theorem projection_apply (K : Submodule ℝ E) (x : E) :
    projection K x = (K.orthogonalProjection x : E) := rfl

theorem projection_adjoint (K : Submodule ℝ E) : adjoint (projection K) = projection K := by
  exact (isSymmetric_iff_isSelfAdjoint _).mp K.orthogonalProjection_isSymmetric

theorem projection_norm_le (K : Submodule ℝ E) (x : E) : ‖projection K x‖ ≤ ‖x‖ := by
  change ‖K.orthogonalProjection x‖ ≤ ‖x‖
  calc
    _ ≤ ‖K.orthogonalProjection‖ * ‖x‖ := K.orthogonalProjection.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right K.orthogonalProjection_norm_le (norm_nonneg x)
    _ = _ := one_mul _

theorem squaredError_comp_projection_le (b : OrthonormalBasis I ℝ E)
    (T : E →ₗ[ℝ] F) (K : Submodule ℝ E) :
    squaredError b (T.comp (projection K)) ≤ squaredError b T := by
  let c := stdOrthonormalBasis ℝ F
  rw [squaredError_adjoint b c, squaredError_adjoint b c, adjoint_comp,
    projection_adjoint]
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (norm_nonneg _) (projection_norm_le K _) 2

theorem projection_dimension (b : OrthonormalBasis I ℝ E) (K : Submodule ℝ E) :
    (∑ i, ‖projection K (b i)‖ ^ 2) = (Module.finrank ℝ K : ℝ) := by
  let c := stdOrthonormalBasis ℝ K
  have he (i : I) : ‖projection K (b i)‖ ^ 2 =
      ∑ j, ‖@Inner.inner ℝ _ _ (c j : E) (b i)‖ ^ 2 := by
    simpa only [projection_apply, ← Submodule.coe_norm,
      Submodule.inner_orthogonalProjection_eq_of_mem_left] using
      (c.sum_sq_norm_inner (K.orthogonalProjection (b i))).symm
  simp_rw [he]
  rw [Finset.sum_comm]
  have hterm (j) : (∑ i, ‖@Inner.inner ℝ _ _ (c j : E) (b i)‖ ^ 2) = 1 := by
    calc
      _ = ∑ i, ‖@Inner.inner ℝ _ _ (b i) (c j : E)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm]
      _ = ‖(c j : E)‖ ^ 2 := b.sum_sq_norm_inner _
      _ = 1 := by change ‖c j‖ ^ 2 = 1; rw [c.norm_eq_one]; norm_num
  simp_rw [hterm]
  simp

theorem gram_symmetric (T : E →ₗ[ℝ] F) :
    (adjoint T ∘ₗ T).IsSymmetric := by
  intro x y
  simp only [LinearMap.comp_apply, adjoint_inner_left, adjoint_inner_right]

theorem gram_norm_formula (T : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E)
    (eigen : I → ℝ) (heig : ∀ i, adjoint T (T (b i)) = eigen i • b i) (x : E) :
    ‖T x‖ ^ 2 = ∑ i, eigen i * ‖@Inner.inner ℝ _ _ (b i) x‖ ^ 2 := by
  have hi (i : I) : @Inner.inner ℝ _ _ (b i) (adjoint T (T x)) =
      eigen i * @Inner.inner ℝ _ _ (b i) x := by
    have h := (gram_symmetric T (b i) x).symm
    simpa only [LinearMap.comp_apply, heig, inner_smul_left, starRingEnd_apply,
      star_trivial] using h
  calc
    _ = @Inner.inner ℝ _ _ (T x) (T x) := (real_inner_self_eq_norm_sq _).symm
    _ = @Inner.inner ℝ _ _ x (adjoint T (T x)) := (adjoint_inner_right T x (T x)).symm
    _ = ∑ i, @Inner.inner ℝ _ _ x (b i) * @Inner.inner ℝ _ _ (b i) (adjoint T (T x)) :=
      (b.sum_inner_mul_inner x _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hi, real_inner_comm x]
      simp only [Real.norm_eq_abs, sq_abs]
      ring

theorem spectral_projection_error (T : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E)
    (eigen : I → ℝ) (heig : ∀ i, adjoint T (T (b i)) = eigen i • b i)
    (K : Submodule ℝ E) :
    squaredError b (T.comp (projection K)) =
      ∑ i, eigen i * ‖projection K (b i)‖ ^ 2 := by
  unfold squaredError
  simp_rw [LinearMap.comp_apply, gram_norm_formula T b eigen heig]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  have hi (j : I) : @Inner.inner ℝ _ _ (b i) (projection K (b j)) =
      @Inner.inner ℝ _ _ (b j) (projection K (b i)) := by
    simp only [projection_apply]
    rw [← K.inner_orthogonalProjection_left_eq_right, real_inner_comm]
  simp_rw [hi]
  exact b.sum_sq_norm_inner _

/-- Every actual competing map satisfies the spectral threshold lower bound,
with its actual range dimension as the rank penalty. -/
theorem rank_penalty_lower_bound (T B : E →ₗ[ℝ] F)
    (b : OrthonormalBasis I ℝ E) (eigen : I → ℝ)
    (heig : ∀ i, adjoint T (T (b i)) = eigen i • b i) (η : ℝ) :
    (∑ i, min (eigen i) η) ≤
      squaredError b (T - B) + η * (Module.finrank ℝ (LinearMap.range B) : ℝ) := by
  let K := (LinearMap.ker B)
  let q := fun i => ‖projection K (b i)‖ ^ 2
  have hq0 (i : I) : 0 ≤ q i := sq_nonneg _
  have hq1 (i : I) : q i ≤ 1 := by
    have h := projection_norm_le K (b i)
    rw [b.norm_eq_one] at h
    simpa [q] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hmin (i : I) : min (eigen i) η ≤ eigen i * q i + η * (1 - q i) := by
    by_cases h : eigen i ≤ η
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hq1 i))]
    · rw [min_eq_right (le_of_not_ge h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (hq0 i)]
  have hBP : (T - B).comp (projection K) = T.comp (projection K) := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, sub_eq_self]
    exact (K.orthogonalProjection x).property
  have herror : (∑ i, eigen i * q i) ≤ squaredError b (T - B) := by
    have h := squaredError_comp_projection_le b (T - B) K
    rw [hBP, spectral_projection_error T b eigen heig] at h
    exact h
  have hdim : (Fintype.card I : ℝ) - (∑ i, q i) =
      (Module.finrank ℝ (LinearMap.range B) : ℝ) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker B
    have hb := Module.finrank_eq_card_basis b.toBasis
    rw [show (∑ i, q i) = (Module.finrank ℝ (LinearMap.ker B) : ℝ) from projection_dimension b K]
    have hr : (Module.finrank ℝ (LinearMap.range B) : ℝ) +
        (Module.finrank ℝ (LinearMap.ker B) : ℝ) = (Fintype.card I : ℝ) := by
      exact_mod_cast hrank.trans hb
    linarith
  calc
    _ ≤ ∑ i, (eigen i * q i + η * (1 - q i)) := Finset.sum_le_sum (fun i _ => hmin i)
    _ = (∑ i, eigen i * q i) + η * (Module.finrank ℝ (LinearMap.range B) : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simpa using congrArg (fun z => (∑ i, eigen i * q i) + η * z) hdim
    _ ≤ _ := add_le_add_right herror _

noncomputable def truncate (T : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E)
    (S : Finset I) : E →ₗ[ℝ] F :=
  ∑ i ∈ S, ((innerSL ℝ (b i)).toLinearMap).smulRight (T (b i))

theorem truncate_apply (T : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E)
    (S : Finset I) (x : E) :
    truncate T b S x = ∑ i ∈ S, @Inner.inner ℝ _ _ (b i) x • T (b i) := by
  simp [truncate, LinearMap.sum_apply]

theorem truncate_basis [DecidableEq I] (T : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E)
    (S : Finset I) (j : I) :
    truncate T b S (b j) = if j ∈ S then T (b j) else 0 := by
  rw [truncate_apply]
  simp [orthonormal_iff_ite.mp b.orthonormal, ite_smul]

theorem truncate_rank_le (T : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E)
    (S : Finset I) : Module.finrank ℝ (LinearMap.range (truncate T b S)) ≤ S.card := by
  classical
  let w : S → F := fun i => T (b i)
  have hr : LinearMap.range (truncate T b S) ≤ Submodule.span ℝ (Set.range w) := by
    rintro y ⟨x, rfl⟩
    rw [truncate_apply]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨i,hi⟩, rfl⟩
  exact (Submodule.finrank_mono hr).trans (by simpa using finrank_range_le_card w)

theorem truncate_error [DecidableEq I] (T : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E)
    (eigen : I → ℝ) (heig : ∀ i, adjoint T (T (b i)) = eigen i • b i)
    (S : Finset I) :
    squaredError b (T - truncate T b S) = ∑ i, if i ∈ S then 0 else eigen i := by
  unfold squaredError
  apply Finset.sum_congr rfl
  intro i _
  simp only [LinearMap.sub_apply, truncate_basis]
  split_ifs with hi
  · simp
  · rw [sub_zero, gram_norm_formula T b eigen heig]
    simp [orthonormal_iff_ite.mp b.orthonormal]

theorem truncate_rank_eq [DecidableEq I] (T : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E)
    (eigen : I → ℝ) (heig : ∀ i, adjoint T (T (b i)) = eigen i • b i)
    (S : Finset I) (hS : ∀ i ∈ S, 0 < eigen i) :
    Module.finrank ℝ (LinearMap.range (truncate T b S)) = S.card := by
  classical
  let w : S → F := fun i => T (b i)
  have hw : LinearIndependent ℝ w := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i hz
      have hi := heig i
      change T (b i) = 0 at hz
      rw [hz, map_zero] at hi
      have hh := smul_eq_zero.mp hi.symm
      exact hh.elim (hS i i.property).ne' (b.toBasis.ne_zero i)
    · intro i j hij
      change @Inner.inner ℝ _ _ (T (b i)) (T (b j)) = 0
      rw [← adjoint_inner_right, heig, inner_smul_right]
      rw [b.orthonormal.inner_eq_zero (fun h => hij (Subtype.ext h)), mul_zero]
  have hs : Submodule.span ℝ (Set.range w) ≤ LinearMap.range (truncate T b S) := by
    apply Submodule.span_le.mpr
    rintro y ⟨i,rfl⟩
    refine ⟨b i, ?_⟩
    rw [truncate_basis, if_pos i.property]
  have hl := Submodule.finrank_mono hs
  have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = S.card := by
    simpa using (linearIndependent_iff_card_eq_finrank_span.mp hw).symm
  rw [hd] at hl
  exact le_antisymm (truncate_rank_le T b S) hl

/-- The threshold truncation attains the global optimum over every linear map.
The Gram eigenbasis is supplied by the finite-dimensional spectral theorem in
`rank_penalized_minimum`, rather than by an assumption about best approximation. -/
theorem threshold_truncation_optimal [DecidableEq I]
    (T : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E) (eigen : I → ℝ)
    (heig : ∀ i, adjoint T (T (b i)) = eigen i • b i) (η : ℝ) (hη : 0 ≤ η) :
    let S := Finset.univ.filter (fun i => η < eigen i)
    squaredError b (T - truncate T b S) +
        η * (Module.finrank ℝ (LinearMap.range (truncate T b S)) : ℝ) =
        ∑ i, min (eigen i) η ∧
      ∀ B : E →ₗ[ℝ] F,
        squaredError b (T - truncate T b S) +
          η * (Module.finrank ℝ (LinearMap.range (truncate T b S)) : ℝ) ≤
        squaredError b (T - B) + η * (Module.finrank ℝ (LinearMap.range B) : ℝ) := by
  classical
  dsimp only
  let S := Finset.univ.filter (fun i => η < eigen i)
  have hr : η * (Module.finrank ℝ (LinearMap.range (truncate T b S)) : ℝ) ≤
      η * (S.card : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast truncate_rank_le T b S) hη
  have he : squaredError b (T - truncate T b S) + η * S.card =
      ∑ i, min (eigen i) η := by
    rw [truncate_error T b eigen heig]
    have hcard : η * (S.card : ℝ) = ∑ i : I, if i ∈ S then η else 0 := by
      simp [Finset.sum_ite, mul_comm]
    rw [hcard, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : η < eigen i
    · simp [S, hi, min_eq_right hi.le]
    · simp [S, hi, min_eq_left (le_of_not_gt hi)]
  have hl := rank_penalty_lower_bound T (truncate T b S) b eigen heig η
  have hu := (add_le_add_left hr (squaredError b (T - truncate T b S)))
  rw [he] at hu
  have heq := le_antisymm hu hl
  refine ⟨heq, ?_⟩
  intro B
  rw [heq]
  exact rank_penalty_lower_bound T B b eigen heig η

/-- Away from threshold ties, every global optimizer has exactly the selected
rank. This rules out a different-rank minimizer with the same objective value. -/
theorem optimal_rank_no_ties [DecidableEq I]
    (T B : E →ₗ[ℝ] F) (b : OrthonormalBasis I ℝ E) (eigen : I → ℝ)
    (heig : ∀ i, adjoint T (T (b i)) = eigen i • b i)
    (η : ℝ) (hη : 0 ≤ η) (hgap : ∀ i, eigen i ≠ η)
    (hopt : ∀ A : E →ₗ[ℝ] F,
      squaredError b (T - B) + η * (Module.finrank ℝ (LinearMap.range B) : ℝ) ≤
      squaredError b (T - A) + η * (Module.finrank ℝ (LinearMap.range A) : ℝ)) :
    Module.finrank ℝ (LinearMap.range B) =
      (Finset.univ.filter (fun i => η < eigen i)).card := by
  classical
  let K := LinearMap.ker B
  let q := fun i => ‖projection K (b i)‖ ^ 2
  let d := fun i => eigen i * q i + η * (1 - q i) - min (eigen i) η
  have hq0 (i : I) : 0 ≤ q i := sq_nonneg _
  have hq1 (i : I) : q i ≤ 1 := by
    have h := projection_norm_le K (b i)
    rw [b.norm_eq_one] at h
    simpa [q] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hd (i : I) : 0 ≤ d i := by
    dsimp [d]
    by_cases h : eigen i ≤ η
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hq1 i))]
    · rw [min_eq_right (le_of_not_ge h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (hq0 i)]
  have hBP : (T - B).comp (projection K) = T.comp (projection K) := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, sub_eq_self]
    exact (K.orthogonalProjection x).property
  have herr : (∑ i, eigen i * q i) ≤ squaredError b (T - B) := by
    have h := squaredError_comp_projection_le b (T - B) K
    rw [hBP, spectral_projection_error T b eigen heig] at h
    exact h
  have hdim : (Fintype.card I : ℝ) - (∑ i, q i) =
      (Module.finrank ℝ (LinearMap.range B) : ℝ) := by
    rw [show (∑ i, q i) = (Module.finrank ℝ K : ℝ) from projection_dimension b K]
    have hr : (Module.finrank ℝ (LinearMap.range B) : ℝ) +
        (Module.finrank ℝ K : ℝ) = (Fintype.card I : ℝ) := by
      exact_mod_cast (LinearMap.finrank_range_add_finrank_ker B).trans
        (Module.finrank_eq_card_basis b.toBasis)
    linarith
  have hupper := hopt (truncate T b (Finset.univ.filter (fun i => η < eigen i)))
  rw [(threshold_truncation_optimal T b eigen heig η hη).1] at hupper
  have hsum : (∑ i, d i) ≤ 0 := by
    have hid : (∑ i, d i) = (∑ i, eigen i * q i) +
        η * (Module.finrank ℝ (LinearMap.range B) : ℝ) - ∑ i, min (eigen i) η := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
      rw [hdim]
    rw [hid]
    linarith
  have hdz (i : I) : d i = 0 := by
    have hle := Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
    exact le_antisymm (hle.trans hsum) (hd i)
  have hqi (i : I) : q i = if η < eigen i then 0 else 1 := by
    have hz := hdz i
    dsimp [d] at hz
    by_cases h : η < eigen i
    · rw [if_pos h]
      rw [min_eq_right h.le] at hz
      have he : (eigen i - η) * q i = 0 := by nlinarith
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hgap i))
    · rw [if_neg h]
      have hh : eigen i < η := lt_of_le_of_ne (le_of_not_gt h) (hgap i)
      rw [min_eq_left hh.le] at hz
      have he : (η - eigen i) * (1 - q i) = 0 := by nlinarith
      have hq := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hgap i).symm)
      linarith
  have hcount : (∑ i, q i) +
      ((Finset.univ.filter (fun i => η < eigen i)).card : ℝ) = (Fintype.card I : ℝ) := by
    have hc : ((Finset.univ.filter (fun i => η < eigen i)).card : ℝ) =
        ∑ i, if η < eigen i then (1 : ℝ) else 0 := by simp [Finset.sum_ite]
    rw [hc, ← Finset.sum_add_distrib]
    simp_rw [hqi]
    have he (i : I) : (if η < eigen i then (0 : ℝ) else 1) +
        (if η < eigen i then 1 else 0) = 1 := by split_ifs <;> norm_num
    simp_rw [he]
    simp
  have he : (Module.finrank ℝ (LinearMap.range B) : ℝ) =
      ((Finset.univ.filter (fun i => η < eigen i)).card : ℝ) := by linarith
  exact_mod_cast he

/-- Unconditional existence of an optimal rank-penalized approximation for
every finite-dimensional real linear map and every nonnegative rank penalty. -/
theorem rank_penalized_minimum (T : E →ₗ[ℝ] F) (c : OrthonormalBasis I ℝ E)
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ A : E →ₗ[ℝ] F, ∀ B : E →ₗ[ℝ] F,
      squaredError c (T - A) + η * (Module.finrank ℝ (LinearMap.range A) : ℝ) ≤
      squaredError c (T - B) + η * (Module.finrank ℝ (LinearMap.range B) : ℝ) := by
  classical
  let hs := gram_symmetric T
  let b := hs.eigenvectorBasis rfl
  let eigen := hs.eigenvalues rfl
  have heig (i) : adjoint T (T (b i)) = eigen i • b i :=
    hs.apply_eigenvectorBasis rfl i
  obtain ⟨_, ho⟩ := threshold_truncation_optimal T b eigen heig η hη
  refine ⟨truncate T b (Finset.univ.filter (fun i => η < eigen i)), ?_⟩
  intro B
  rw [squaredError_basis_independent c b, squaredError_basis_independent c b]
  exact ho B

theorem squaredError_matrix {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (A : Matrix M N ℝ) :
    squaredError (EuclideanSpace.basisFun N ℝ) (Matrix.toEuclideanLin A) =
      ∑ i, ∑ j, (A i j) ^ 2 := by
  have he (i : M) (j : N) :
      (Matrix.toEuclideanLin A (EuclideanSpace.basisFun N ℝ j)) i = A i j := by
    change ((EuclideanSpace.basisFun M ℝ).repr
      (Matrix.toEuclideanLin A (EuclideanSpace.basisFun N ℝ j))) i = A i j
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simpa only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply] using congrArg (fun B : Matrix M N ℝ => B i j)
      (LinearMap.toMatrix_toLin (EuclideanSpace.basisFun N ℝ).toBasis
        (EuclideanSpace.basisFun M ℝ).toBasis A)
  unfold squaredError
  simp_rw [PiLp.norm_sq_eq_of_L2, he, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_comm

theorem matrix_rank_linear_rank {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (A : Matrix M N ℝ) :
    A.rank = Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun M ℝ).toBasis
    (EuclideanSpace.basisFun N ℝ).toBasis

/-- The paper's matrix objective uses the ordinary squared-entry Frobenius
error and Matrix.rank, connected explicitly to the Hilbert-space proof. -/
theorem matrix_rank_penalized_minimum {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (A : Matrix M N ℝ) (η : ℝ) (hη : 0 ≤ η) :
    ∃ B : Matrix M N ℝ, ∀ C : Matrix M N ℝ,
      (∑ i, ∑ j, (A i j - B i j) ^ 2) + η * B.rank ≤
      (∑ i, ∑ j, (A i j - C i j) ^ 2) + η * C.rank := by
  let e : Matrix M N ℝ ≃ₗ[ℝ]
      (EuclideanSpace ℝ N →ₗ[ℝ] EuclideanSpace ℝ M) := Matrix.toEuclideanLin
  obtain ⟨B, hB⟩ := rank_penalized_minimum (e A) (EuclideanSpace.basisFun N ℝ) η hη
  refine ⟨e.symm B, ?_⟩
  intro C
  have h := hB (e C)
  have hb : B = e (e.symm B) := (e.apply_symm_apply B).symm
  rw [hb, ← map_sub, ← map_sub] at h
  simpa only [e, squaredError_matrix, ← matrix_rank_linear_rank, Matrix.sub_apply] using h

end TongWorld.RankApproximation
