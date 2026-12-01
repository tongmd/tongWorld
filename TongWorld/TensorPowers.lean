import TongWorld.TensorEntropy

/-! # Entropy of an actual arbitrary finite tensor power -/
namespace TongWorld
open scoped BigOperators Matrix Kronecker ComplexOrder
noncomputable section
universe u
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem posSemidef_kronecker (A : Matrix n n ℂ) (B : Matrix m m ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  rw [kronecker_spectral_representation A B hA.1 hB.1,unitaryDiagonalHom_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ ((hA.1.eigenvalues i.1*hB.1.eigenvalues i.2 : ℝ) : ℂ)
  exact Complex.zero_le_real.mpr (mul_nonneg (hA.eigenvalues_nonneg i.1) (hB.eigenvalues_nonneg i.2))

def tensorPowerIndex (n : Type u) : ℕ → Type u
  | 0 => PUnit
  | k+1 => n × tensorPowerIndex n k

instance tensorPowerIndexFintype {n : Type u} [Fintype n] :
    (k : ℕ) → Fintype (tensorPowerIndex n k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k+1 => letI := tensorPowerIndexFintype (n := n) k
           inferInstanceAs (Fintype (n × tensorPowerIndex n k))

instance tensorPowerIndexDecidableEq {n : Type u} [DecidableEq n] :
    (k : ℕ) → DecidableEq (tensorPowerIndex n k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k+1 => letI := tensorPowerIndexDecidableEq (n := n) k
           inferInstanceAs (DecidableEq (n × tensorPowerIndex n k))

def matrixTensorPower (A : Matrix n n ℂ) :
    (k : ℕ) → Matrix (tensorPowerIndex n k) (tensorPowerIndex n k) ℂ
  | 0 => 1
  | k+1 => A ⊗ₖ matrixTensorPower A k

theorem matrixTensorPower_positive (A : Matrix n n ℂ) (hA : A.PosSemidef) (k : ℕ) :
    (matrixTensorPower A k).PosSemidef := by
  induction k with
  | zero => exact Matrix.PosSemidef.one
  | succ k ih => exact posSemidef_kronecker A (matrixTensorPower A k) hA ih

theorem matrixTensorPower_trace (A : Matrix n n ℂ) (hA : A.trace = 1) (k : ℕ) :
    (matrixTensorPower A k).trace = 1 := by
  induction k with
  | zero => simp [matrixTensorPower,tensorPowerIndex,Matrix.trace]
  | succ k ih =>
    change (A ⊗ₖ matrixTensorPower A k).trace = 1
    rw [Matrix.trace_kronecker,hA,ih,one_mul]

/-- The N-copy entropy is proved for the recursively constructed tensor-power
density matrix itself, including its positivity and normalization. -/
theorem matrixEntropy_tensorPower (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (htr : A.trace = 1) (k : ℕ) :
    matrixEntropy (matrixTensorPower A k) = (k : ℝ)*matrixEntropy A := by
  induction k with
  | zero =>
    have he := matrixEntropy_unitary_diagonal
      (1 : unitary (Matrix (tensorPowerIndex n 0) (tensorPowerIndex n 0) ℂ))
      (1 : tensorPowerIndex n 0 → ℝ)
    simpa [matrixTensorPower,unitaryDiagonalHom_apply,Real.negMulLog] using he
  | succ k ih =>
    change matrixEntropy (A ⊗ₖ matrixTensorPower A k) = _
    rw [matrixEntropy_kronecker A (matrixTensorPower A k) hA
      (matrixTensorPower_positive A hA k) htr (matrixTensorPower_trace A htr k),ih,Nat.cast_succ]
    ring

end
end TongWorld
