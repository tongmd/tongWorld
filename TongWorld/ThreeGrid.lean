import TongWorld.CutIntegral

/-! # Integral residuals for the order-three identity at rank two -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {m d : ℕ} {ε : ℝ}

private theorem three_rank_iff (Z : Matrix (Fin 3) (Fin 3) ℝ) :
    Z.rank ≤ 2 ↔ Z.det = 0 := by
  constructor
  · intro hz
    by_contra hn
    have hr := Z.rank_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
    rw [Fintype.card_fin] at hr
    omega
  · intro hdet
    by_contra! h
    have hu : IsUnit Z := by
      apply mulVec_surjective_iff_isUnit.mp
      change Function.Surjective Z.mulVecLin
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_pi, Fintype.card_fin]
      change Z.rank = 3
      have := Z.rank_le_width
      omega
    exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)) hdet

private theorem three_numerator (hd : 0 < d) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (Z : Matrix (Fin 3) (Fin 3) ℝ) (ha : ∀ i j, Z i j = (A i j:ℝ)/d) :
    Z.rank ≤ 2 ↔ A.det = 0 := by
  have hA : (Int.castRingHom ℝ).mapMatrix A = (d:ℝ) • Z := by
    ext i j
    change (A i j:ℝ) = (d:ℝ) * Z i j
    rw [ha, mul_div_cancel₀ _ (by positivity)]
  have he : (A.det:ℝ) = (d:ℝ)^Fintype.card (Fin 3) * Z.det := by
    change (Int.castRingHom ℝ) A.det = _
    rw [RingHom.map_det, hA, det_smul]
  have hc : (A.det:ℝ) = 0 ↔ A.det = 0 := Int.cast_eq_zero
  rw [three_rank_iff, ← hc, he,
    mul_eq_zero, or_iff_right (by positivity)]

private theorem three_cast (A K : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    ((((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - A - ((m:ℤ)*d) • K) i j : ℤ) : ℝ) =
      (d:ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - A i j - (m:ℝ) * d * K i j := by
  change (((d:ℤ) * (1 : Matrix (Fin 3) (Fin 3) ℤ) i j - A i j -
    (m:ℤ) * d * K i j : ℤ) : ℝ) = _
  simp [Matrix.one_apply, apply_ite Int.cast]

private theorem three_energy (hd : 0 < d) (F : Matrix (Fin 3) (Fin 3) ℤ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hf : ∀ i j, (F i j:ℝ) = (d:ℝ)*E i j) :
    (∑ i, ∑ j, (F i j:ℝ)^2) ≤ (d:ℝ)^2 * (ε^2 * 3) ↔
      (∑ i, ∑ j, E i j ^ 2) ≤ ε^2 * ∑ i, ∑ j, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)^2 := by
  simp only [hf, mul_pow, ← Finset.mul_sum, identity_energy, Fintype.card_fin, Nat.cast_ofNat]
  exact ⟨fun h => le_of_mul_le_mul_left h (by positivity),
    fun h => mul_le_mul_of_nonneg_left h (sq_nonneg _)⟩

private theorem three_lift_aux (hd : 0 < d) (F K : Matrix (Fin 3) (Fin 3) ℤ)
    (h : ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K).det = 0) :
    let A := (d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K
    ∃ Z : Matrix (Fin 3) (Fin 3) ℝ, Z.rank ≤ 2 ∧ (∀ i j, Z i j = (A i j:ℝ)/d) ∧
      ∀ i j, Z i j + (m:ℝ)*K i j + (F i j:ℝ)/d = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  intro A
  let Z : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (A i j:ℝ) / d
  refine ⟨Z, (three_numerator hd A Z (fun _ _ => rfl)).mpr h, fun _ _ => rfl, ?_⟩
  intro i j
  rw [show Z i j = (A i j:ℝ) / d from rfl]
  unfold A
  rw [three_cast]
  field_simp
  ring

/-- A singular corrected integer numerator gives a real rank-two output
with the prescribed correction and residual. -/
theorem three_lift (hd : 0 < d) (F K : Matrix (Fin 3) (Fin 3) ℤ)
    (h : ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K).det = 0) :
    ∃ Z : Matrix (Fin 3) (Fin 3) ℝ, Z.rank ≤ 2 ∧
      ∀ i j, Z i j + (m:ℝ)*K i j + (F i j:ℝ)/d = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  obtain ⟨Z,hZ,_,he⟩ := three_lift_aux hd F K h
  exact ⟨Z,hZ,he⟩

/-- Clearing the denominator leaves precisely an integral energy bound
and a vanishing determinant. -/
theorem three_grid (hd : 0 < d) :
    CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) m 2 d ε ↔
      ∃ F K : Matrix (Fin 3) (Fin 3) ℤ,
        (∑ i, ∑ j, (F i j:ℝ)^2) ≤ (d:ℝ)^2 * (ε^2 * 3) ∧
        ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K).det = 0 := by
  constructor
  · rintro ⟨_,A,K,Z,E,hz,ha,h,hE⟩
    let F := (d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - A - ((m:ℤ)*d) • K
    have hf (i j : Fin 3) : (F i j:ℝ) = (d:ℝ) * E i j := by
      unfold F
      rw [three_cast]
      have ha' := (eq_div_iff (by positivity : (d:ℝ) ≠ 0)).mp (ha i j)
      linear_combination ha' - (d:ℝ) * h i j
    refine ⟨F,K,(three_energy hd F E hf).mpr hE,?_⟩
    have he : (d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K = A := by
      unfold F
      abel
    rw [he]
    exact (three_numerator hd A Z ha).mp hz
  · rintro ⟨F,K,hF,h⟩
    obtain ⟨Z,hz,ha,he⟩ := three_lift_aux hd F K h
    let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (F i j:ℝ)/d
    refine ⟨hd,_,K,Z,E,hz,ha,he,(three_energy hd F E ?_).mp hF⟩
    intro i j
    exact (mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)).symm

end TongWorld.ArithmeticCuts
