import TongWorld.CutIntegral

/-! # Rank certificates from residual congruences -/

namespace TongWorld.ArithmeticCuts

/-- A scalar diagonal minus a multiple of an integer matrix has full rank
whenever the modulus does not divide the scalar. Cancel the common divisor
before applying Bézout's identity and reducing to an identity matrix. -/
theorem residue_rank {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} {a : ℤ}
    (hm : 2 ≤ m) (hbad : ¬ (m:ℤ) ∣ a) (K : Matrix I I ℤ) (B : Matrix I I ℝ)
    (hB : ∀ i j, B i j = (a:ℝ) * (1 : Matrix I I ℝ) i j - (m:ℝ) * K i j) :
    B.rank = Fintype.card I := by
  have hm' : 0 < (m:ℤ) := by omega
  obtain ⟨g,x,y,hg,hcop,ha,hmy⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a hm'.ne')
  have hy : 1 < y := by
    have hy0 : 0 < y := by
      have hg' : (0:ℤ) < g := by omega
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hg'.le)) (hmy ▸ hm')
    by_contra! hn
    have hy1 : y = 1 := by omega
    rw [hy1, one_mul] at hmy
    exact hbad ⟨x, by rw [ha,hmy,mul_comm]⟩
  obtain ⟨u,v,huv⟩ := Int.gcd_dvd_iff.mp (show Int.gcd x y ∣ 1 by rw [hcop])
  have huv' : (1:ℝ) = (x:ℝ) * u + (y:ℝ) * v := by exact_mod_cast huv
  have ha' : (a:ℝ) = (x:ℝ) * g := by exact_mod_cast ha
  have hm'' : (m:ℝ) = (y:ℝ) * g := by exact_mod_cast hmy
  let C : Matrix I I ℤ := Matrix.of fun i j =>
    (1 : Matrix I I ℤ) i j - y * (v * (1 : Matrix I I ℤ) i j + u * K i j)
  have hmod : (Int.castRingHom (ZMod y.toNat)).mapMatrix C = 1 := by
    have hyz : (y : ZMod y.toNat) = 0 := by
      have hy' := Int.toNat_of_nonneg (show 0 ≤ y by omega)
      calc
        (y : ZMod y.toNat) = ((y.toNat:ℤ) : ZMod y.toNat) :=
          congrArg (Int.cast : ℤ → ZMod y.toNat) hy'.symm
        _ = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
    ext i j
    change ((C i j:ℤ) : ZMod y.toNat) = _
    simp [C, hyz, Matrix.one_apply, apply_ite Int.cast]
  have hC : (Int.castRingHom ℝ).mapMatrix C =
      Matrix.diagonal (fun _ : I => (u:ℝ) / g) * B := by
    ext i j
    rw [Matrix.diagonal_mul, hB, ha', hm'']
    change ((C i j:ℤ) : ℝ) = _
    simp only [C, Matrix.of_apply, Int.cast_sub, Int.cast_mul, Int.cast_add,
      Matrix.one_apply, apply_ite Int.cast, Int.cast_one, Int.cast_zero]
    have hg' : (g:ℝ) ≠ 0 := by positivity
    field_simp
    split <;> nlinarith only [huv']
  have hc := congruent_identity (show 1 < y.toNat by omega) C hmod
  rw [hC] at hc
  exact le_antisymm (Matrix.rank_le_card_width B) (hc ▸ Matrix.rank_mul_le_right _ _)

/-- Retain rows with no error off the diagonal and diagonal error either
zero or a fixed grid value. A forbidden residue bounds their number. -/
theorem residue_rows_rank {I : Type*} [Fintype I] [DecidableEq I] {R m d : ℕ}
    (hm : 2 ≤ m) (σ : ℤ) (hbad : ¬ (m:ℤ) ∣ (d:ℤ) - σ)
    (G : Matrix I I ℤ) (Z E : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ) * G i j + E i j = (1 : Matrix I I ℝ) i j)
    (T : Finset I) (ht : ∀ i ∈ T, (E i i = 0 ∨ (d:ℝ) * E i i = (σ:ℝ)) ∧
      ∀ j, i ≠ j → E i j = 0) : T.card ≤ R := by
  let w (i : T) : ℤ := if E i i = 0 then (d:ℤ) - σ else d
  let K : Matrix T T ℤ := Matrix.of fun i j => w i * G i j
  let D := Matrix.diagonal (fun i : T => (w i:ℝ))
  let U := Z.submatrix (fun i : T => i.val) (fun j : T => j.val)
  have hB (i j : T) : (D * U) i j =
      (((d:ℤ) - σ:ℤ):ℝ) * (1 : Matrix T T ℝ) i j - (m:ℝ) * K i j := by
    have hij := h i j
    have ⟨hi,hi'⟩ := ht i i.property
    simp only [Matrix.one_apply, Subtype.val_inj] at hij
    simp only [D, U, K, Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.one_apply, Int.cast_mul]
    by_cases he : i = j
    · subst j
      rw [if_pos rfl] at hij ⊢
      by_cases he : E i i = 0
      · rw [he, add_zero] at hij
        rw [show w i = (d:ℤ) - σ from if_pos he]
        linear_combination (((d:ℤ) - σ:ℤ):ℝ) * hij
      · rw [show w i = (d:ℤ) from if_neg he, Int.cast_sub, Int.cast_natCast]
        linear_combination (d:ℝ) * hij - hi.resolve_left he
    · rw [if_neg he, hi' _ (fun h => he (Subtype.ext h)), add_zero] at hij
      rw [if_neg he]
      linear_combination (w i:ℝ) * hij
  have hr := residue_rank hm hbad K (D * U) hB
  rw [Fintype.card_coe] at hr
  rw [← hr]
  exact (Matrix.rank_mul_le_right D U).trans
    ((rank_selection_le Z (fun i : T => i.val) (fun j : T => j.val)).trans hz)

end TongWorld.ArithmeticCuts
