import TongWorld.SpectralDynamics

/-! # Page--Wootters differentiation for a finite joint Hilbert space

The joint vector is represented by its two-index complex amplitude matrix.
The stationary equation is the actual sum of clock and system Hamiltonian
actions. No Schrödinger equation for the conditional state is assumed.
-/
namespace TongWorld
open scoped BigOperators ComplexConjugate Matrix

section
variable {C S : Type*} [Fintype C] [Fintype S]

noncomputable def conditionalAmplitude (Ψ : Matrix C S ℂ) (c : C → ℂ) : S → ℂ :=
  fun s => ∑ i, star (c i) * Ψ i s

theorem conditionalAmplitude_smul (Ψ : Matrix C S ℂ) (c : C → ℂ) (z : ℂ) :
    conditionalAmplitude Ψ (z • c) = star z • conditionalAmplitude Ψ c := by
  ext s
  simp [conditionalAmplitude, star_mul, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

theorem conditionalAmplitude_neg (Ψ : Matrix C S ℂ) (c : C → ℂ) :
    conditionalAmplitude (-Ψ) c = -conditionalAmplitude Ψ c := by
  ext s
  simp [conditionalAmplitude]

/-- Move the self-adjoint clock Hamiltonian from the clock ket to the clock
index of the stationary joint vector. -/
theorem conditionalAmplitude_clock_action (Ψ : Matrix C S ℂ)
    (H : Matrix C C ℂ) (hH : H.IsHermitian) (c : C → ℂ) :
    conditionalAmplitude Ψ (H *ᵥ c) = conditionalAmplitude (H * Ψ) c := by
  ext s
  simp only [conditionalAmplitude, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hh : star (H i j) = H j i := congrFun (congrFun hH j) i
  rw [hh]
  ring

theorem conditionalAmplitude_system_action (Ψ : Matrix C S ℂ)
    (H : Matrix S S ℂ) (c : C → ℂ) :
    conditionalAmplitude (Ψ * H.transpose) c = H *ᵥ conditionalAmplitude Ψ c := by
  ext s
  simp only [conditionalAmplitude, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The stationary joint constraint gives the opposite conditional action of
the two Hamiltonians. -/
theorem stationary_conditional_action (Ψ : Matrix C S ℂ)
    (HC : Matrix C C ℂ) (HS : Matrix S S ℂ) (hHC : HC.IsHermitian)
    (hstationary : HC * Ψ + Ψ * HS.transpose = 0) (c : C → ℂ) :
    conditionalAmplitude Ψ (HC *ᵥ c) = -(HS *ᵥ conditionalAmplitude Ψ c) := by
  rw [conditionalAmplitude_clock_action Ψ HC hHC]
  have hh : HC * Ψ = -(Ψ * HS.transpose) := eq_neg_of_add_eq_zero_left hstationary
  rw [hh, conditionalAmplitude_neg, conditionalAmplitude_system_action]

/-- Differentiating the clock bra produces the conditional Schrödinger
derivative, including the conjugation-induced sign change. The clock derivative
is the premise describing the clock trajectory, not the conclusion for ψ. -/
theorem page_wootters_hasDerivAt (Ψ : Matrix C S ℂ)
    (HC : Matrix C C ℂ) (HS : Matrix S S ℂ) (hHC : HC.IsHermitian)
    (hstationary : HC * Ψ + Ψ * HS.transpose = 0)
    (ℏ : ℝ) (clock : ℝ → C → ℂ) (t : ℝ)
    (hclock : ∀ i, HasDerivAt (fun u => clock u i)
      (((-Complex.I / (ℏ : ℂ)) • (HC *ᵥ clock t)) i) t) (s : S) :
    HasDerivAt (fun u => conditionalAmplitude Ψ (clock u) s)
      (((-Complex.I / (ℏ : ℂ)) • (HS *ᵥ conditionalAmplitude Ψ (clock t))) s) t := by
  have hd := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (hclock i).star.mul_const (Ψ i s))
  have he : (∑ i, star (((-Complex.I / (ℏ : ℂ)) • (HC *ᵥ clock t)) i) * Ψ i s) =
      (((-Complex.I / (ℏ : ℂ)) • (HS *ᵥ conditionalAmplitude Ψ (clock t))) s) := by
    change conditionalAmplitude Ψ ((-Complex.I / (ℏ : ℂ)) • (HC *ᵥ clock t)) s = _
    rw [conditionalAmplitude_smul, stationary_conditional_action Ψ HC HS hHC hstationary]
    simp [Complex.star_def, Complex.conj_I, div_neg, neg_div]
  convert hd using 1
  exact he.symm

/-- The physical form iℏ∂tψ=HSψ, requiring the stated nonzero clock unit ℏ. -/
theorem page_wootters_schrodinger (Ψ : Matrix C S ℂ)
    (HC : Matrix C C ℂ) (HS : Matrix S S ℂ) (hHC : HC.IsHermitian)
    (hstationary : HC * Ψ + Ψ * HS.transpose = 0)
    (ℏ : ℝ) (hℏ : ℏ ≠ 0) (clock : ℝ → C → ℂ) (t : ℝ)
    (hclock : ∀ i, HasDerivAt (fun u => clock u i)
      (((-Complex.I / (ℏ : ℂ)) • (HC *ᵥ clock t)) i) t) (s : S) :
    Complex.I * (ℏ : ℂ) * deriv (fun u => conditionalAmplitude Ψ (clock u) s) t =
      (HS *ᵥ conditionalAmplitude Ψ (clock t)) s := by
  rw [(page_wootters_hasDerivAt Ψ HC HS hHC hstationary ℏ clock t hclock s).deriv]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hh : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  field_simp [hh] <;> ring_nf <;> simp [Complex.I_sq]

end

section ExponentialClock
variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S]

/-- The clock trajectory is the actual finite-dimensional Hamiltonian
exponential, evaluated on its initial state. -/
noncomputable def matrixClock (HC : Matrix C C ℂ) (ℏ : ℝ)
    (c₀ : EuclideanSpace ℂ C) (t : ℝ) (i : C) : ℂ :=
  unitaryEvolution ((ℏ : ℂ)⁻¹ • Matrix.toEuclideanCLM (n := C) (𝕜 := ℂ) HC) t c₀ i

theorem matrixClock_hasDerivAt (HC : Matrix C C ℂ) (ℏ : ℝ)
    (c₀ : EuclideanSpace ℂ C) (t : ℝ) (i : C) :
    HasDerivAt (fun u => matrixClock HC ℏ c₀ u i)
      (((-Complex.I / (ℏ : ℂ)) • (HC *ᵥ matrixClock HC ℏ c₀ t)) i) t := by
  let ev := (EuclideanSpace.proj i : EuclideanSpace ℂ C →L[ℂ] ℂ).restrictScalars ℝ
  have hd := ev.hasFDerivAt.comp_hasDerivAt t
    (unitaryState_hasDerivAt ((ℏ : ℂ)⁻¹ • Matrix.toEuclideanCLM (n := C) (𝕜 := ℂ) HC) c₀ t)
  have hcoef (v : EuclideanSpace ℂ C) :
      (Matrix.toEuclideanCLM (n := C) (𝕜 := ℂ) HC v) i = (HC *ᵥ fun j => v j) i :=
    congrFun (Matrix.piLp_equiv_toEuclideanCLM HC v) i
  convert hd using 1
  change (-Complex.I / (ℏ : ℂ)) * (HC *ᵥ matrixClock HC ℏ c₀ t) i =
    (-Complex.I) * ((ℏ : ℂ)⁻¹ * (Matrix.toEuclideanCLM (n := C) (𝕜 := ℂ) HC
      (unitaryEvolution ((ℏ : ℂ)⁻¹ • Matrix.toEuclideanCLM (n := C) (𝕜 := ℂ) HC) t c₀)) i)
  rw [hcoef]
  simp only [div_eq_mul_inv, mul_assoc]
  rfl

/-- Complete finite Page--Wootters chain starting from the exponential clock,
with no clock differential equation left as a hypothesis. -/
theorem page_wootters_exponential_clock (Ψ : Matrix C S ℂ)
    (HC : Matrix C C ℂ) (HS : Matrix S S ℂ) (hHC : HC.IsHermitian)
    (hstationary : HC * Ψ + Ψ * HS.transpose = 0)
    (ℏ : ℝ) (hℏ : ℏ ≠ 0) (c₀ : EuclideanSpace ℂ C) (t : ℝ) (s : S) :
    Complex.I * (ℏ : ℂ) *
      deriv (fun u => conditionalAmplitude Ψ (matrixClock HC ℏ c₀ u) s) t =
        (HS *ᵥ conditionalAmplitude Ψ (matrixClock HC ℏ c₀ t)) s :=
  page_wootters_schrodinger Ψ HC HS hHC hstationary ℏ hℏ _ t
    (matrixClock_hasDerivAt HC ℏ c₀ t) s

end ExponentialClock
end TongWorld
