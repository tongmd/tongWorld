import TongWorld.CutIntegral

/-! # A congruence forced by an intact set of rows -/

namespace TongWorld.ArithmeticCuts
open Matrix

private theorem det_replace_identity {S K : Type*} [Fintype S] [DecidableEq S] [CommRing K]
    (i : S) (v : S → K) : ((1 : Matrix S S K).updateRow i v).det = v i := by
  have he : (∑ k, v k • (1 : Matrix S S K) k) = v := by
    funext j
    simp [Finset.sum_apply, Matrix.one_apply]
  simpa only [he, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix S S K) i v

/-- Scaling just the exceptional row clears the minor. The other rows
reduce to identity rows even for a composite modulus. -/
theorem saturated_minor {I : Type*} [Fintype I] [DecidableEq I] {R m d : ℕ}
    (hd : 0 < d) (G : Matrix I I ℤ) (Z E : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ) * G i j + E i j = (1 : Matrix I I ℝ) i j)
    (i : I) (T : Finset I) (hT : T.card = R) (hi : i ∉ T)
    (hzero : ∀ k ∈ T, ∀ j, E k j = 0) (w : I → ℤ)
    (hw : ∀ j, (d:ℝ) * E i j = (w j:ℝ)) :
    (m:ℤ) ∣ (d:ℤ) - w i := by
  let S := insert i T
  let p : S := ⟨i, Finset.mem_insert_self _ _⟩
  let f : S → I := Subtype.val
  let A := Z.submatrix f f
  have hdet : A.det = 0 := by
    by_contra hne
    have hr : A.rank = Fintype.card S :=
      Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    have hs : Fintype.card S = R + 1 := by
      rw [Fintype.card_coe, show S = insert i T from rfl, Finset.card_insert_of_not_mem hi, hT]
    have hle : A.rank ≤ R := (rank_selection_le Z f f).trans hz
    rw [hr, hs] at hle
    exact Nat.not_succ_le_self _ hle
  let H : Matrix S S ℤ := Matrix.of fun x y =>
    (1 : Matrix I I ℤ) (f x) (f y) - (m : ℤ) * G (f x) (f y)
  have hH (x y : S) : (H x y : ℝ) = A x y + E (f x) (f y) := by
    have hone : ((1 : Matrix I I ℤ) (f x) (f y) : ℝ) =
        (1 : Matrix I I ℝ) (f x) (f y) := by simp [Matrix.one_apply, apply_ite Int.cast]
    simp only [H, Matrix.of_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hone,
      A, Matrix.submatrix_apply]
    linarith only [h (f x) (f y)]
  let v (y : S) := (d : ℤ) * H p y - w (f y)
  let B := H.updateRow p v
  have hB : (Int.castRingHom ℝ).mapMatrix B = A.updateRow p ((d:ℝ) • A p) := by
    ext x y
    change (B x y : ℝ) = _
    by_cases hx : x = p
    · subst x
      simp only [B, Matrix.updateRow_self, v, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        hH, Pi.smul_apply, smul_eq_mul, mul_add]
      rw [show f p = i from rfl, hw, add_sub_cancel_right]
    · have hxT : f x ∈ T := (Finset.mem_insert.mp x.property).resolve_left
        (fun he => hx (Subtype.ext he))
      rw [show B x = H x from Matrix.updateRow_ne hx, Matrix.updateRow_ne hx, hH,
        hzero _ hxT, add_zero]
  have hB0 : B.det = 0 := by
    suffices hb : (B.det : ℝ) = 0 by exact_mod_cast hb
    change (Int.castRingHom ℝ) B.det = 0
    rw [RingHom.map_det, hB, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      mul_eq_zero_iff_left (by positivity : (d:ℝ) ≠ 0), hdet]
  have hmod : H.map (Int.cast : ℤ → ZMod m) = 1 := by
    ext x y
    simp [H, f, Matrix.one_apply, ZMod.natCast_self, apply_ite Int.cast, Subtype.val_inj]
  have hm := (Int.castRingHom (ZMod m)).map_det B
  rw [hB0, map_zero] at hm
  change 0 = ((H.updateRow p v).map (Int.cast : ℤ → ZMod m)).det at hm
  rw [Matrix.map_updateRow, hmod, det_replace_identity] at hm
  have hp : (H p p : ZMod m) = 1 := by
    simpa only [Matrix.map_apply, Matrix.one_apply_eq] using
      congrArg (fun M : Matrix S S (ZMod m) => M p p) hmod
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
  simpa only [Function.comp_apply, v, Int.cast_sub, Int.cast_mul, hp, mul_one,
    show f p = i from rfl] using hm.symm

end TongWorld.ArithmeticCuts
