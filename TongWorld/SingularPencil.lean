import TongWorld.SingularGrid

/-! # Singular residuals sharing an integral outer product -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I] [DecidableEq I] {p d : ℕ} {ε : ℝ}

private theorem singular_outer (F T : Matrix I I ℤ) (u v : I → ℤ) (a : ℤ)
    (hn : 0 < Fintype.card I) (hd : 0 < d) (he : 0 ≤ ε)
    (hf : ∀ i j, F i j = (d:ℤ)*T i j - a*u i*v j)
    (hef : ∀ i j, |(F i j:ℝ)| ≤ (d:ℝ)*ε)
    (hsmall : (d:ℝ)*((Fintype.card I:ℝ)*ε)^Fintype.card I < 1) :
    F.det = 0 := by
  let A : Matrix I I ℤ := Matrix.of fun i j => a*u i*v j
  let L : Matrix I Unit ℝ := Matrix.of fun i _ => (a:ℝ)*u i
  let Q : Matrix Unit I ℝ := Matrix.of fun _ j => (v j:ℝ)
  have hA : (Int.castRingHom ℝ).mapMatrix A = L * Q := by
    ext i j
    change (A i j:ℝ) = _
    simp [A, L, Q, Matrix.mul_apply]
  refine singular_grid hn hd he F T A ?_ ?_ hef hsmall
  · ext i j
    exact hf i j
  · rw [hA]
    exact (Matrix.rank_mul_le_left L Q).trans ((Matrix.rank_le_card_width L).trans (by simp))

/-- The same rank-one term occurs in both residuals up to a scalar, so
the pencil still has a rank-one numerator after evaluation at p. -/
theorem singular_pencil (F G T U : Matrix I I ℤ) (u v : I → ℤ) (a b : ℤ)
    (hn : 0 < Fintype.card I) (hd : 0 < d) (he : 0 ≤ ε)
    (hf : ∀ i j, F i j = (d:ℤ)*T i j - a*u i*v j)
    (hg : ∀ i j, G i j = (d:ℤ)*U i j - b*u i*v j)
    (hef : ∀ i j, |(F i j:ℝ)| ≤ (d:ℝ)*ε*Fintype.card I)
    (heg : ∀ i j, |(G i j:ℝ)| ≤ (d:ℝ)*ε*Fintype.card I)
    (hsmall : (d:ℝ)*((Fintype.card I:ℝ)*((1+(p:ℝ))*ε*Fintype.card I))^Fintype.card I < 1) :
    F.det = 0 ∧ (F + (p:ℤ) • G).det = 0 := by
  let D := (d:ℝ)*ε*Fintype.card I
  have hD : D + (p:ℝ)*D = (d:ℝ)*((1+(p:ℝ))*ε*Fintype.card I) := by unfold D; ring
  constructor
  · refine singular_outer F T u v a hn hd (by positivity) hf ?_ hsmall
    intro i j
    rw [← hD]
    exact (hef i j).trans (le_add_of_nonneg_right (by unfold D; positivity))
  · refine singular_outer _ (T + (p:ℤ) • U) u v (a + p*b) hn hd (by positivity) ?_ ?_ hsmall
    · intro i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hf, hg]
      ring
    · intro i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, ← hD]
      refine (abs_add_le _ _).trans (add_le_add (hef i j) ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
      exact mul_le_mul_of_nonneg_left (heg i j) (Nat.cast_nonneg _)

end TongWorld.ArithmeticCuts
