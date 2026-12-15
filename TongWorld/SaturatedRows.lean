import TongWorld.CutIntegral

/-! # Rigidity at the integral energy bound -/

namespace TongWorld.ArithmeticCuts

/-- Within one integer unit of the minimal scaled energy, the residual vanishes
on a full set of R rows and its entries in grid units belong to {-1,0,1}. -/
theorem saturated_rows {I : Type*} [Fintype I] [DecidableEq I] {R s m d : ℕ}
    (hn : Fintype.card I = s + R) (hm : 2 ≤ m) (hd : 0 < d)
    (A G : Matrix I I ℤ) (Z E : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (ha : ∀ i j, Z i j = (A i j:ℝ) / d)
    (h : ∀ i j, Z i j + (m:ℝ) * G i j + E i j = (1 : Matrix I I ℝ) i j)
    (herr : (d:ℝ)^2 * (∑ i, ∑ j, E i j ^ 2) < s + 1) :
    (∃ T : Finset I, T.card = R ∧ ∀ i ∈ T, ∀ j, E i j = 0) ∧
    ∀ i j, (d:ℝ)*E i j = 0 ∨ (d:ℝ)*E i j = 1 ∨ (d:ℝ)*E i j = -1 := by
  let F : Matrix I I ℤ := Matrix.of fun i j =>
    (d:ℤ) * ((1 : Matrix I I ℤ) i j - (m:ℤ) * G i j) - A i j
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have grid (i j : I) : (d:ℝ) * E i j = (F i j:ℝ) := by
    have he : E i j = (1 : Matrix I I ℝ) i j - (m:ℝ) * G i j - (A i j:ℝ) / d := by
      rw [← ha]
      linarith only [h i j]
    rw [he]
    simp only [F, Matrix.of_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Matrix.one_apply,
      apply_ite Int.cast, Int.cast_one, Int.cast_zero]
    field_simp
    ring
  have hegrid : energy F = (d:ℝ)^2 * (∑ i, ∑ j, E i j^2) := by
    simp only [energy, ← grid, mul_pow, ← Finset.mul_sum]
  have heInt : ((∑ i, ∑ j, (F i j)^2 : ℤ):ℝ) = energy F := by simp [energy]
  rw [← hegrid, ← heInt] at herr
  have hlt : (∑ i, ∑ j, (F i j)^2 : ℤ) < (s:ℤ)+1 := by exact_mod_cast herr
  have hle : energy F ≤ (s:ℝ) := by
    rw [← heInt]
    exact_mod_cast (show (∑ i, ∑ j, (F i j)^2 : ℤ) ≤ (s:ℤ) by omega)
  let T := intact F
  have hzero (i : I) (hi : i ∈ T) (j : I) : E i j = 0 := by
    have hg := grid i j
    rw [(Finset.mem_filter.mp hi).2 j, Int.cast_zero] at hg
    exact (mul_eq_zero.mp hg).resolve_left hd'
  have hcap : T.card ≤ R := by
    let B : Matrix T T ℤ := Matrix.of fun i j =>
      (if i = j then 1 else 0) - (m:ℤ) * G i j
    have hb : (Int.castRingHom (ZMod m)).mapMatrix B = 1 := by
      ext i j
      change (↑((if i = j then 1 else 0 : ℤ) - (m : ℤ) * G i j) : ZMod m) = _
      simp [Matrix.one_apply, ZMod.natCast_self, apply_ite Int.cast]
    have hb' : (Int.castRingHom ℝ).mapMatrix B =
        Z.submatrix (fun i : T => i.val) (fun j : T => j.val) := by
      ext i j
      have hij := h i.val j.val
      rw [hzero _ i.property _, add_zero, Matrix.one_apply] at hij
      change (↑((if i = j then 1 else 0 : ℤ) - (m:ℤ) * G i j) : ℝ) = Z i j
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, eq_sub_iff_add_eq.mpr hij]
      simp only [Subtype.val_inj, apply_ite Int.cast, Int.cast_one, Int.cast_zero]
    have hr := congruent_identity hm B hb
    rw [hb', Fintype.card_coe] at hr
    rw [← hr]
    exact (rank_selection_le Z (fun i : T => i.val) (fun j : T => j.val)).trans hz
  have hc : T.card = R := by
    apply le_antisymm hcap
    have hh : (Fintype.card I:ℝ) ≤ (T.card:ℝ) + s := (lost_rows F).trans (add_le_add le_rfl hle)
    have hnat : Fintype.card I ≤ T.card + s := by exact_mod_cast hh
    omega
  let c (i : I) : ℝ := if ∀ j, F i j = 0 then 1 else 0
  let r (i : I) := ∑ j, (F i j:ℝ)^2
  have hlo (i : I) : 1 ≤ c i + r i := by
    unfold c
    split
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rename_i hi
      obtain ⟨j,hj⟩ := not_forall.mp hi
      rw [zero_add]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => (F i j:ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      change 1 ≤ (F i j:ℝ)^2
      rw [one_le_sq_iff_one_le_abs]
      exact_mod_cast (Int.one_le_abs hj)
  have hsum : ∑ i, (c i + r i) ≤ ∑ _i : I, (1:ℝ) := by
    have hcsum : (∑ i, c i) = (R:ℝ) := by
      unfold c
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc
    rw [Finset.sum_add_distrib, hcsum, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul,
      mul_one, Nat.cast_add]
    change (R:ℝ) + energy F ≤ (s : ℝ) + R
    linarith only [hle]
  have hrow (i : I) : c i + r i ≤ 1 := by
    by_contra! hgt
    exact (not_lt_of_ge hsum) (Finset.sum_lt_sum (fun i _ => hlo i) ⟨i, Finset.mem_univ _, hgt⟩)
  refine ⟨⟨T,hc,hzero⟩, ?_⟩
  intro i j
  have hp : 0 ≤ c i := by unfold c; split <;> norm_num
  have hj : (F i j:ℝ)^2 ≤ r i := Finset.single_le_sum (f := fun j => (F i j:ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hh : (F i j:ℝ)^2 ≤ 1 := by linarith only [hrow i,hj,hp]
  have hs : (F i j)^2 ≤ (1:ℤ) := by exact_mod_cast hh
  have h1 : F i j ≤ 1 := by nlinarith
  have h2 : -1 ≤ F i j := by nlinarith
  rw [grid]
  exact_mod_cast (show F i j = 0 ∨ F i j = 1 ∨ F i j = -1 by omega)

end TongWorld.ArithmeticCuts
