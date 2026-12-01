import TongWorld.MetricInverse
import TongWorld.ClassicalFields
import TongWorld.FisherFields

/-! # Levi–Civita connection of an actual coordinate metric

Metric components are functions on continuous coordinate space. The lower
Christoffel expression uses their Frechet partial derivatives, and raising its
first index uses the actual nonsingular matrix inverse. -/
namespace TongWorld
open scoped BigOperators Matrix

noncomputable def lowerChristoffel {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (a b c : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1/2 : ℝ) * (partialD (fun y => g y a c) b x +
    partialD (fun y => g y a b) c x - partialD (fun y => g y b c) a x)

noncomputable def leviCivitaConnection {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (a b c : Fin n) (x : Fin n → ℝ) : ℝ :=
  ((g x)⁻¹ *ᵥ fun d => lowerChristoffel g d b c x) a

theorem leviCivita_lowering {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hdet : ∀ x, (g x).det ≠ 0) (a b c : Fin n) (x : Fin n → ℝ) :
    (∑ d, g x a d * leviCivitaConnection g d b c x) = lowerChristoffel g a b c x := by
  change (g x *ᵥ ((g x)⁻¹ *ᵥ fun d => lowerChristoffel g d b c x)) a = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet x)),
    Matrix.one_mulVec]

theorem lowerChristoffel_symmetric {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ x i j, g x i j = g x j i) (a b c : Fin n) (x : Fin n → ℝ) :
    lowerChristoffel g a b c x = lowerChristoffel g a c b x := by
  have he : (fun y => g y b c) = fun y => g y c b := funext (fun y => hsym y b c)
  unfold lowerChristoffel
  rw [he]
  ring

theorem leviCivita_torsion_free {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ x i j, g x i j = g x j i) (a b c : Fin n) (x : Fin n → ℝ) :
    leviCivitaConnection g a b c x = leviCivitaConnection g a c b x := by
  unfold leviCivitaConnection
  simp_rw [lowerChristoffel_symmetric g hsym _ b c x]

/-- Metric compatibility of the constructed Levi–Civita connection. -/
theorem leviCivita_metric_compatible {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hdet : ∀ x, (g x).det ≠ 0) (hsym : ∀ x i j, g x i j = g x j i)
    (i j k : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => g y i j) k x =
      (∑ d, g x i d * leviCivitaConnection g d k j x) +
      (∑ d, g x j d * leviCivitaConnection g d k i x) := by
  rw [leviCivita_lowering g hdet, leviCivita_lowering g hdet]
  have h₁ : (fun y => g y j i) = fun y => g y i j := funext (fun y => hsym y j i)
  have h₂ : (fun y => g y j k) = fun y => g y k j := funext (fun y => hsym y j k)
  have h₃ : (fun y => g y k i) = fun y => g y i k := funext (fun y => hsym y k i)
  unfold lowerChristoffel
  rw [h₁, h₂, h₃]
  ring

theorem lowerChristoffel_affine {n : ℕ}
    (g h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ i j, Differentiable ℝ (fun y => g y i j))
    (hh : ∀ i j, Differentiable ℝ (fun y => h y i j))
    (ε : ℝ) (a b c : Fin n) (x : Fin n → ℝ) :
    lowerChristoffel (fun y => g y + ε • h y) a b c x =
      lowerChristoffel g a b c x + ε * lowerChristoffel h a b c x := by
  simp only [lowerChristoffel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [partialD_add_const_mul _ _ (hg a c) (hh a c),
    partialD_add_const_mul _ _ (hg a b) (hh a b),
    partialD_add_const_mul _ _ (hg b c) (hh b c)]
  ring

/-- Actual variation of the metric's Levi–Civita connection under an affine
metric perturbation. Both inverse-metric and spatial-derivative contributions
are obtained from derivatives of the defining functions. -/
theorem leviCivita_metric_hasDerivAt {n : ℕ}
    (g h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ i j, Differentiable ℝ (fun y => g y i j))
    (hh : ∀ i j, Differentiable ℝ (fun y => h y i j))
    (a b c : Fin n) (x : Fin n → ℝ) (hdet : (g x).det ≠ 0) :
    HasDerivAt (fun ε : ℝ => leviCivitaConnection (fun y => g y + ε • h y) a b c x)
      (((-(g x)⁻¹ * h x * (g x)⁻¹) *ᵥ (fun d => lowerChristoffel g d b c x)) a +
        ((g x)⁻¹ *ᵥ (fun d => lowerChristoffel h d b c x)) a) 0 := by
  letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.normedSpace
  have hcurve : HasDerivAt (fun ε : ℝ => g x + ε • h x) (h x) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (g x)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (h x))
  have hInv := matrix_inv_hasDerivAt (fun ε : ℝ => g x + ε • h x) (h x) 0 hcurve
    (by simpa using hdet)
  simp only [zero_smul, add_zero] at hInv
  have hL (d : Fin n) : HasDerivAt
      (fun ε : ℝ => lowerChristoffel (fun y => g y + ε • h y) d b c x)
      (lowerChristoffel h d b c x) 0 := by
    have he := funext (fun ε => lowerChristoffel_affine g h hg hh ε d b c x)
    rw [he]
    simpa using (hasDerivAt_const (0 : ℝ) (lowerChristoffel g d b c x)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (lowerChristoffel h d b c x))
  have hd := HasDerivAt.sum (u := Finset.univ) (fun d _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hInv a) d).mul (hL d))
  simpa only [leviCivitaConnection, Matrix.mulVec, dotProduct, zero_smul, add_zero,
    Finset.sum_add_distrib] using hd

end TongWorld
