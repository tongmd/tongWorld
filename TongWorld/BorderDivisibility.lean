import TongWorld.ArithmeticMinor
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # A divisibility identity for slices with a common outer product -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Replacing a column of B with a column of Q leaves all columns
proportional to u modulo d. Cramer's identity does not require B
to be invertible. -/
private theorem cramer_column_dvd (d a₀ a₂ : ℤ) (u v : J → ℤ)
    (H₀ H₂ B Q : Matrix J J ℤ)
    (hB : B = d • H₀ - a₀ • vecMulVec u v)
    (hQ : Q = d • H₂ - a₂ • vecMulVec u v) (k l : J) :
    d^(Fintype.card J - 1) ∣ (B.adjugate * Q) k l := by
  let w (j : J) := if j = k then -a₂ * v l else -a₀ * v j
  let H := H₀.updateCol k (fun i => H₂ i l)
  have hcol : B.updateCol k (fun i => Q i l) = vecMulVec u w + d • H := by
    ext i j
    simp only [hB,hQ,H,w,Matrix.updateCol_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.add_apply,vecMulVec_apply]
    split <;> ring
  let L : Matrix J Unit ℝ := Matrix.of fun i _ => (u i:ℝ)
  let R : Matrix Unit J ℝ := Matrix.of fun _ j => (w j:ℝ)
  have hr : ((Int.castRingHom ℝ).mapMatrix (vecMulVec u w)).rank ≤ 1 := by
    have hfac : (Int.castRingHom ℝ).mapMatrix (vecMulVec u w) = L * R := by
      ext i j
      change ((u i * w j : ℤ):ℝ) = _
      simp [L,R,Matrix.mul_apply]
    rw [hfac]
    exact (Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width L).trans (by simp))
  change d^(Fintype.card J - 1) ∣ (B.adjugate *ᵥ (fun i => Q i l)) k
  rw [← cramer_eq_adjugate_mulVec,cramer_apply,hcol]
  exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hr _))
    (rank_deficit_dvd_det (vecMulVec u w) H d)

/-- Replace the left slice by its outer product part using column
divisibility, then do the same on the right using the transposed rule. -/
private theorem border_reduction (d a₀ a₁ a₂ : ℤ) (u v : J → ℤ)
    (H₀ H₁ H₂ B P Q : Matrix J J ℤ)
    (hB : B = d • H₀ - a₀ • vecMulVec u v)
    (hP : P = d • H₁ - a₁ • vecMulVec u v)
    (hQ : Q = d • H₂ - a₂ • vecMulVec u v) (k l : J) :
    d^Fintype.card J ∣ (P * B.adjugate * Q) k l -
      a₁*a₂*(vecMulVec u v * B.adjugate * vecMulVec u v) k l := by
  let U := vecMulVec u v
  have ht : Uᵀ = vecMulVec v u := by
    ext i j
    exact mul_comm _ _
  have hrow (i j : J) : d^(Fintype.card J - 1) ∣ (U * B.adjugate) i j := by
    change d^(Fintype.card J - 1) ∣ (U * B.adjugate)ᵀ j i
    rw [Matrix.transpose_mul, Matrix.adjugate_transpose]
    apply cramer_column_dvd d a₀ (-1) v u H₀ᵀ 0
    · rw [hB,transpose_sub,transpose_smul,transpose_smul,← ht]
    · simp [ht]
  have hn : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨k⟩
  have hp : d^Fintype.card J = d*d^(Fintype.card J - 1) := by
    rw [← pow_succ',Nat.sub_add_cancel hn]
  have hleft : d^Fintype.card J ∣ d * (H₁ * (B.adjugate * Q)) k l := by
    rw [hp,Matrix.mul_apply]
    refine mul_dvd_mul_left _ (Finset.dvd_sum fun j _ => ?_)
    exact dvd_mul_of_dvd_right (cramer_column_dvd d a₀ a₂ u v H₀ H₂ B Q hB hQ j l) _
  have hright : d^Fintype.card J ∣ d * ((U * B.adjugate) * H₂) k l := by
    rw [hp,Matrix.mul_apply]
    refine mul_dvd_mul_left _ (Finset.dvd_sum fun j _ => ?_)
    exact dvd_mul_of_dvd_left (hrow k j) _
  convert dvd_sub hleft (dvd_mul_of_dvd_right hright a₁) using 1
  simp only [U,hP,hQ,← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The shared outer product gives a symmetric residue modulo d raised
to the matrix size, including when d or one of the coefficients vanishes. -/
theorem border_divisibility (d a₀ a₁ a₂ : ℤ) (u v : J → ℤ)
    (H₀ H₁ H₂ B P Q : Matrix J J ℤ)
    (hB : B = d • H₀ - a₀ • vecMulVec u v)
    (hP : P = d • H₁ - a₁ • vecMulVec u v)
    (hQ : Q = d • H₂ - a₂ • vecMulVec u v) (k l : J) :
    d ^ Fintype.card J ∣ (P * B.adjugate * Q) k l - (Q * B.adjugate * P) k l := by
  have hp := border_reduction d a₀ a₁ a₂ u v H₀ H₁ H₂ B P Q hB hP hQ k l
  have hq := border_reduction d a₀ a₂ a₁ u v H₀ H₂ H₁ B Q P hB hQ hP k l
  rw [mul_comm a₂ a₁] at hq
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hp hq

end TongWorld.ArithmeticCuts
