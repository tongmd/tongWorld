import TongWorld.MultiMerge
import TongWorld.SingularGrid
import TongWorld.PrimitiveKernel
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Denominator bounds from a subspace of addition slices -/

namespace TongWorld.ArithmeticCuts

open Matrix Module

private theorem flat_select {I J K : Type*} [Field K] [Fintype I] [Fintype J]
    (B : Matrix I J K) {s : ℕ} (hs : B.rank = s) :
    ∃ r : Fin s ↪ I, LinearIndependent K (B.row ∘ r) := by
  obtain ⟨L,j,hj,hspan,hli⟩ := exists_linearIndependent' K B.row
  letI : Fintype L := Fintype.ofInjective j hj
  have hsize : Fintype.card L = s := by
    rw [← hs, B.rank_eq_finrank_span_row, ← hspan]
    exact (finrank_span_eq_card hli).symm
  let e := (Fintype.equivFinOfCardEq hsize).symm
  exact ⟨⟨j ∘ e, hj.comp e.injective⟩, hli.comp e e.injective⟩

/-- Extract a nonsingular minor of any size up to the rank. -/
theorem flat_minor_of_le {I J K : Type*} [Field K] [Fintype I] [Fintype J]
    (B : Matrix I J K) {s : ℕ} (hle : s ≤ B.rank) :
    ∃ (r : Fin s ↪ I) (c : Fin s ↪ J), (B.submatrix r c).det ≠ 0 := by
  obtain ⟨u, hu⟩ := flat_select B rfl
  let r := (Fin.castLEEmb hle).trans u
  let A := B.submatrix r id
  have hA : LinearIndependent K A.row := hu.comp _ (Fin.castLEEmb hle).injective
  have hs : Aᵀ.rank = s := by rw [rank_transpose, hA.rank_matrix, Fintype.card_fin]
  obtain ⟨c, hc⟩ := flat_select Aᵀ hs
  have hcols : LinearIndependent K (B.submatrix r c).col := hc
  exact ⟨r,c,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hcols))⟩

/-- A minor that survives modulo p is nonzero over the reals. -/
theorem flat_rank_mod {I J : Type*} [Fintype I] [Fintype J] {p : ℕ}
    (hp : p.Prime) (H : Matrix I J ℤ) :
    (H.map (Int.castRingHom (ZMod p))).rank ≤ (H.map (Int.castRingHom ℝ)).rank := by
  letI : Fact p.Prime := ⟨hp⟩
  let B := H.map (Int.castRingHom (ZMod p))
  obtain ⟨r,c,hdet⟩ := flat_minor_of_le B le_rfl
  let T := H.submatrix r c
  have hd : ((Int.castRingHom (ZMod p)).mapMatrix T).det ≠ 0 := hdet
  have ht : T.det ≠ 0 := by
    intro h
    exact hd (by rw [← RingHom.map_det, h, map_zero])
  have hx : ((Int.castRingHom ℝ).mapMatrix T).rank = B.rank := by
    rw [Matrix.rank_of_isUnit, Fintype.card_fin]
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (by change (T.det:ℝ) ≠ 0; exact_mod_cast ht)
  exact hx.ge.trans (rank_selection_le (H.map (Int.castRingHom ℝ)) r c)

/-- All square column selections are singular, so one primitive relation
annihilates the whole rectangular matrix. -/
private theorem flat_kernel {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] {p : ℕ}
    (hp : 1 < p) (F : Matrix J K ℤ) (hf : ∀ f : J → K, (F.submatrix id f).det = 0) :
    ∃ v : J → ℤ, (∃ i, (v i : ZMod p) ≠ 0) ∧ v ᵥ* F = 0 := by
  have hgram : (F*Fᵀ).det = 0 := by
    calc
      _ = ∑ f : J → K, (F.submatrix id f).det * ∏ i, F i (f i) := by
        simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.submatrix_apply, id_eq, Finset.prod_univ_sum, Finset.mul_sum,
          Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hf]
  obtain ⟨v,hv,hz⟩ := primitive_kernel hp _ hgram
  refine ⟨v,hv,?_⟩
  apply dotProduct_self_eq_zero.mp
  rw [← dotProduct_mulVec, Matrix.mulVec_vecMul, hz, dotProduct_zero]

theorem flat_singular {J : Type*} [Fintype J] [DecidableEq J] {d R : ℕ} {u : ℝ}
    (hd : 0 < d) (hu : 0 ≤ u) (F T A : Matrix J J ℤ) (hF : F = (d:ℤ) • T - A)
    (hr : ((Int.castRingHom ℝ).mapMatrix A).rank ≤ R)
    (hsum : (∑ i, ∑ j, (F i j:ℝ)^2) ≤ (Fintype.card J:ℝ)*((d:ℝ)*u)^2)
    (hlt : (d:ℝ)^R * u^Fintype.card J < 1) : F.det = 0 := by
  rcases hu.eq_or_lt with hu | hu
  · subst u
    have hn : 0 < Fintype.card J := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,pow_zero,mul_one] at hlt
      exact not_le_of_gt hlt (one_le_pow₀ (by exact_mod_cast hd))
    have hz : F = 0 := by
      ext i j
      have hh : (F i j:ℝ)^2 ≤ 0 := by
        simp only [mul_zero,zero_pow (by decide : 2 ≠ 0)] at hsum
        refine le_trans ?_ hsum
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (F i j:ℝ)^2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        exact Finset.single_le_sum (f := fun j => (F i j:ℝ)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have he : (F i j:ℝ) = 0 := by nlinarith
      exact_mod_cast he
    rw [hz, Matrix.det_zero (Fintype.card_pos_iff.mp hn)]
  exact singular_grid_frobenius hd hu F T A hF hr hsum hlt

/-- Each column of a selected flattening spends at most the total error
budget. This also controls square selections with repeated columns. -/
private theorem flat_column_energy {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (σ : J ↪ I) (E : I → I → I → ℝ) (i k : I) :
    (∑ j, E (σ j) i k ^ 2) ≤ ∑ x, ∑ y, ∑ z, E x y z ^ 2 := by
  let g := fun x => ∑ y, ∑ z, E x y z ^ 2
  have heach (x : I) : E x i k ^ 2 ≤ g x := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => ∑ z, E x y z ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun z => E x i z ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  refine (Finset.sum_le_sum fun j _ => heach (σ j)).trans ?_
  rw [← Finset.sum_image σ.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The denominator-cleared CP numerator has rank at most the number
of products, also before selecting rows or columns. -/
theorem flat_cp_rank {I : Type*} [Fintype I] {d R : ℕ}
    (hd : 0 < d) (a b c : Fin R → I → ℝ) (A : I → I → I → ℤ)
    (ha : ∀ i j k, ∑ l, a l i * b l j * c l k = (A i j k : ℝ)/d) :
    ((Matrix.of fun i (x : I × I) => A i x.1 x.2).map (Int.castRingHom ℝ)).rank ≤ R := by
  let S := Matrix.of fun i l => (d:ℝ) * a l i
  let T := Matrix.of fun l (x : I × I) => b l x.1 * c l x.2
  have hU : (Matrix.of fun i (x : I × I) => A i x.1 x.2).map (Int.castRingHom ℝ) = S*T := by
    ext i x
    change (A i x.1 x.2 : ℝ) = _
    rw [Matrix.mul_apply]
    have h := congrArg (fun t : ℝ => (d:ℝ)*t) (ha i x.1 x.2)
    dsimp only at h
    rw [mul_div_cancel₀ _ (by positivity), Finset.mul_sum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun _ _ =>
      by simp only [S,T,Matrix.of_apply,mul_assoc])
  rw [hU]
  simpa only [Fintype.card_fin] using
    (Matrix.rank_mul_le_left S T).trans (Matrix.rank_le_card_width S)

/-- The Frobenius estimate for a square selection of the scaled residual. -/
theorem flat_column_bound {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {d : ℕ} {ε : ℝ} (σ : J ↪ I) (f : J → I × I) (F : Matrix J J ℤ)
    (E : I → I → I → ℝ) (hF : ∀ i j, (F i j:ℝ) = (d:ℝ)*E (σ i) (f j).1 (f j).2)
    (hE : (∑ i, ∑ j, ∑ k, E i j k ^ 2) ≤ ε^2 * (Fintype.card I:ℝ)^2) :
    (∑ i, ∑ j, (F i j:ℝ)^2) ≤ (Fintype.card J:ℝ)*((d:ℝ)*((Fintype.card I:ℝ)*|ε|))^2 := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : J, ((d:ℝ)*((Fintype.card I:ℝ)*|ε|))^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [hF,mul_pow,← Finset.mul_sum,sq_abs]
      exact mul_le_mul_of_nonneg_left ((flat_column_energy σ E (f j).1 (f j).2).trans
        (hE.trans_eq (mul_comm _ _))) (sq_nonneg _)
    _ = _ := by simp

/-- A small denominator would give an integer lift of one primitive
combination of the selected slices with real rank at most R. -/
private theorem flat_contraction {I J : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype J] [DecidableEq J] {p m R d : ℕ} {ε : ℝ} (σ : J ↪ I)
    (hp : p.Prime) (hf : MultiFeasible (fun i j : I => i+j) m R d ε)
    (hlt : (d:ℝ)^R * ((Fintype.card I:ℝ) * |ε|) ^ Fintype.card J < 1) :
    ∃ (v : J → ℤ) (U : Matrix I I ℤ), (∃ j, (v j : ZMod p) ≠ 0) ∧
      ((Int.castRingHom ℝ).mapMatrix U).rank ≤ R ∧
      ∀ i k, (m:ℤ) ∣ (∑ j, if σ j+i=k then v j else 0) - U i k := by
  obtain ⟨hd,a,b,c,A,G,E,ha,h,hE⟩ := hf
  let H (j : J) (i k : I) : ℤ :=
    (if σ j+i=k then 1 else 0) - (m:ℤ)*G (σ j) i k
  let F : Matrix J (I×I) ℤ :=
    Matrix.of fun j t => (d:ℤ)*H j t.1 t.2 - A (σ j) t.1 t.2
  have hreal (j : J) (i k : I) :
      (H j i k:ℝ) = (∑ l, a l (σ j)*b l i*c l k) + E (σ j) i k := by
    simp only [H,Int.cast_sub,Int.cast_mul,Int.cast_natCast,apply_ite Int.cast,
      Int.cast_one,Int.cast_zero]
    linarith only [h (σ j) i k]
  have hF (j : J) (t : I×I) : (F j t:ℝ) = (d:ℝ)*E (σ j) t.1 t.2 := by
    simp only [F,Matrix.of_apply,Int.cast_sub,Int.cast_mul,Int.cast_natCast,hreal,ha,
      mul_add,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),add_sub_cancel_left]
  have hs (f : J → I×I) : (F.submatrix id f).det = 0 := by
    let T := Matrix.of fun i j : J => H i (f j).1 (f j).2
    let B := Matrix.of fun i j : J => A (σ i) (f j).1 (f j).2
    let W := Matrix.of fun i (x : I × I) => A i x.1 x.2
    have hr : ((Int.castRingHom ℝ).mapMatrix B).rank ≤ R :=
      (rank_selection_le (W.map (Int.castRingHom ℝ)) σ f).trans (flat_cp_rank hd a b c A ha)
    exact flat_singular hd (by positivity) (F.submatrix id f) T B rfl hr
      (flat_column_bound σ f (F.submatrix id f) E (fun i j => hF i (f j)) hE) hlt
  obtain ⟨v,hv,hz⟩ := flat_kernel hp.one_lt F hs
  have herr (i k : I) : ∑ j, (v j:ℝ)*E (σ j) i k = 0 := by
    have hh : ∑ j, v j * F j (i,k) = 0 := congrFun hz (i,k)
    have he := congrArg (Int.cast : ℤ → ℝ) hh
    simp only [Int.cast_sum,Int.cast_mul,hF,Int.cast_zero] at he
    apply mul_left_cancel₀ (show (d:ℝ) ≠ 0 by positivity)
    rw [mul_zero,Finset.mul_sum]
    exact Eq.trans (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) he
  let U : Matrix I I ℤ := Matrix.of fun i k => ∑ j, v j*H j i k
  let L := Matrix.of fun i l => ∑ j, (v j:ℝ)*(a l (σ j)*b l i)
  let Q := Matrix.of fun l k => c l k
  have hU : (Int.castRingHom ℝ).mapMatrix U = L*Q := by
    ext i k
    change (U i k:ℝ) = _
    simp only [U,Matrix.of_apply,Int.cast_sum,Int.cast_mul,hreal,mul_add,
      Finset.sum_add_distrib,herr,add_zero,Finset.mul_sum,Matrix.mul_apply,L,Q,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨v,U,hv,?_,?_⟩
  · rw [hU]
    simpa only [Fintype.card_fin] using
      (Matrix.rank_mul_le_left L Q).trans (Matrix.rank_le_card_width L)
  · intro i k
    refine ⟨∑ j, v j * G (σ j) i k,?_⟩
    rw [Finset.mul_sum]
    simp only [U,Matrix.of_apply,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [H,mul_sub,mul_ite,mul_one,mul_zero]
    ring

/-- If each nontrivial combination of the chosen addition slices has rank
above the budget modulo p, the residual must have full row rank on these
slices. The denominator then pays for the volume of a maximal minor. -/
theorem flat_cut_lower {I J : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype J] [DecidableEq J] {p m R d : ℕ} {ε : ℝ} (σ : J ↪ I)
    (hp : p.Prime) (hpm : p ∣ m) (_hm : 2 ≤ m)
    (hcut : ∀ x : J → ZMod p, (∃ j, x j ≠ 0) →
      R < (Matrix.of fun i k : I => ∑ j, if σ j + i = k then x j else 0).rank)
    (hf : MultiFeasible (fun i j : I => i+j) m R d ε) :
    1 ≤ (d:ℝ)^R * ((Fintype.card I:ℝ) * |ε|) ^ Fintype.card J := by
  by_contra! hlt
  obtain ⟨v,U,hv,hr,hdiv⟩ := flat_contraction σ hp hf hlt
  have hmod : (Int.castRingHom (ZMod p)).mapMatrix U =
      (Matrix.of fun i k : I => ∑ j, if σ j+i=k then (v j:ZMod p) else 0) := by
    ext i k
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (dvd_trans (show (p:ℤ) ∣ (m:ℤ) by exact_mod_cast hpm) (hdiv i k))
    simp only [Int.cast_sub,Int.cast_sum,apply_ite Int.cast,Int.cast_zero,sub_eq_zero] at hh
    exact hh.symm
  apply not_le_of_gt (hcut (fun j => v j) hv)
  rw [← hmod]
  exact (flat_rank_mod hp U).trans hr

/-- A second primitive kernel vector on a larger row set forces a
vanishing convolution modulo any prescribed power of the prime. -/
theorem flat_pair_power_lower {I J K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {p m R d a : ℕ} {ε : ℝ}
    (σ : J ↪ I) (τ : K ↪ I) (hp : p.Prime) (hpm : p^a ∣ m)
    (hR : R < Fintype.card K)
    (hcut : ∀ x : J → ℤ, (∃ j, (x j : ZMod p) ≠ 0) →
      ∀ y : K → ℤ, (∃ k, (y k : ZMod p) ≠ 0) →
      ¬ ∀ z : I, (p:ℤ)^a ∣ ∑ j, ∑ k, if σ j + τ k = z then x j * y k else 0)
    (hf : MultiFeasible (fun i j : I => i+j) m R d ε) :
    1 ≤ (d:ℝ)^R * ((Fintype.card I:ℝ) * |ε|) ^ Fintype.card J := by
  by_contra! hlt
  obtain ⟨x,U,hx,hr,hdiv⟩ := flat_contraction σ hp hf hlt
  have hs (f : K → I) : ((U.submatrix τ id).submatrix id f).det = 0 := by
    change (U.submatrix τ f).det = 0
    by_contra hn
    have hu : IsUnit ((Int.castRingHom ℝ).mapMatrix (U.submatrix τ f)) := by
      rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
      exact isUnit_iff_ne_zero.mpr (by change ((U.submatrix τ f).det:ℝ) ≠ 0; exact_mod_cast hn)
    apply not_le_of_gt hR
    rw [← Matrix.rank_of_isUnit _ hu]
    exact (rank_selection_le ((Int.castRingHom ℝ).mapMatrix U) τ f).trans hr
  obtain ⟨y,hy,hzero⟩ := flat_kernel hp.one_lt (U.submatrix τ id) hs
  apply hcut x hx y hy
  intro z
  have hz : ∑ k, y k * U (τ k) z = 0 := congrFun hzero z
  have hsub (A : ℤ) : A = A - ∑ k, y k * U (τ k) z := by rw [hz,sub_zero]
  rw [Finset.sum_comm,hsub (∑ k, ∑ j, if σ j+τ k=z then x j*y k else 0),
    ← Finset.sum_sub_distrib]
  refine dvd_trans (show (p:ℤ)^a ∣ (m:ℤ) by exact_mod_cast hpm) (Finset.dvd_sum fun k _ => ?_)
  have h := dvd_mul_of_dvd_right (hdiv (τ k) z) (y k)
  rw [mul_sub,Finset.mul_sum] at h
  simpa only [mul_ite,ite_mul,mul_zero,zero_mul,mul_comm (y k)] using h

/-- A second primitive kernel vector on a larger row set forces a
vanishing convolution modulo the square of the prime. -/
theorem flat_pair_lower {I J K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {p m R d : ℕ} {ε : ℝ}
    (σ : J ↪ I) (τ : K ↪ I) (hp : p.Prime) (hpm : p^2 ∣ m)
    (hR : R < Fintype.card K)
    (hcut : ∀ x : J → ℤ, (∃ j, (x j : ZMod p) ≠ 0) →
      ∀ y : K → ℤ, (∃ k, (y k : ZMod p) ≠ 0) →
      ¬ ∀ z : I, (p:ℤ)^2 ∣ ∑ j, ∑ k, if σ j + τ k = z then x j * y k else 0)
    (hf : MultiFeasible (fun i j : I => i+j) m R d ε) :
    1 ≤ (d:ℝ)^R * ((Fintype.card I:ℝ) * |ε|) ^ Fintype.card J := by
  exact flat_pair_power_lower σ τ hp hpm hR hcut hf

end TongWorld.ArithmeticCuts
