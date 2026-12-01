import TongWorld.PureStateEntropy

/-! # Actual entropy and optimality of the binary predictive state -/
namespace TongWorld
open scoped BigOperators Matrix ComplexOrder
noncomputable section

theorem binarySignalDensity_actual_entropy (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    matrixEntropy (binarySignalDensity p) = finiteEntropy (binarySignalSpectrum p) := by
  let u : Fin 2 → ℂ := ![(Real.sqrt p : ℂ), (Real.sqrt (1-p) : ℂ)]
  let v : Fin 2 → ℂ := ![(Real.sqrt (1-p) : ℂ), (Real.sqrt p : ℂ)]
  have h0 := Real.sq_sqrt hp
  have h1 := Real.sq_sqrt (sub_nonneg.mpr hp1)
  have hu : dotProduct (star u) u = 1 := by
    dsimp [u]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, Complex.conj_ofReal]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hv : dotProduct (star v) v = 1 := by
    dsimp [v]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, Complex.conj_ofReal]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hd : binarySignalDensity p = purePairDensity u v := by
    rw [binarySignalDensity_eq_ensemble p hp hp1]
    ext i j
    simp [purePairDensity, dyad, Matrix.vecMulVec, u, v, Complex.real_smul]
    ring
  have hz : dotProduct (star u) v =
      ((2*Real.sqrt (p*(1-p)) : ℝ) : ℂ) := by
    rw [Real.sqrt_mul hp (1-p)]
    dsimp [u,v]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [hd, purePairDensity_entropy u v hu hv, hz,
    binarySignalSpectrum_eq_overlap, overlapSpectrum_entropy]
  congr 2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The candidate's actual density entropy is minimal among all equal-prior
pure-state encodings producing the same two binary measurement distributions. -/
theorem binary_predictive_entropy_optimal {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Fin 2 → Matrix n n ℂ) (hpos : ∀ j, (E j).PosSemidef)
    (hsum : ∑ j, E j = 1) (u v : n → ℂ)
    (hu : dotProduct (star u) u = 1) (hv : dotProduct (star v) v = 1)
    (hu0 : (effectForm (E 0) u u).re = p)
    (hu1 : (effectForm (E 1) u u).re = 1-p)
    (hv0 : (effectForm (E 0) v v).re = 1-p)
    (hv1 : (effectForm (E 1) v v).re = p) :
    matrixEntropy (binarySignalDensity p) ≤ matrixEntropy (purePairDensity u v) := by
  rw [binarySignalDensity_actual_entropy p hp hp1,
    binarySignalSpectrum_eq_overlap, overlapSpectrum_entropy]
  have hb := povm_purePair_entropy_bound E hpos hsum u v hu hv
  simpa only [Fin.sum_univ_two, hu0, hu1, hv0, hv1, mul_comm (1-p) p,
    ← two_mul] using hb

end
end TongWorld
