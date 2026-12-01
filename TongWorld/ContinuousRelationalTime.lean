import TongWorld.SpectralDynamics

/-! # Relational differentiation without a finite-dimensional clock

A joint amplitude is represented by its bounded conjugate-linear clock
contraction Q. This includes Hilbert--Schmidt contractions of joint vectors.
The differential theorem uses Hamiltonian linear maps on the whole stated
carriers; the exponential corollary treats bounded Hamiltonians. No finite-
dimensional assumption is imposed. Densely defined unbounded Hamiltonians
require separate domain embeddings and invariance/differentiability checks.
-/
namespace TongWorld
noncomputable section

variable {C S : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def conjugateLinearReal (Q : C →L⋆[ℂ] S) : C →L[ℝ] S where
  toFun := Q
  map_add' := map_add Q
  map_smul' r x := by
    rw [← Complex.coe_smul, map_smulₛₗ]
    simp
  cont := Q.continuous

/-- The joint stationary constraint is Q HC + HS Q = 0, where Q is
conjugate-linear. Differentiation then gives the conditional state equation. -/
theorem continuous_page_wootters_hasDerivAt (Q : C →L⋆[ℂ] S)
    (HC : C →ₗ[ℂ] C) (HS : S →ₗ[ℂ] S)
    (hstationary : ∀ x, Q (HC x) + HS (Q x) = 0)
    (ℏ : ℝ) (clock : ℝ → C) (t : ℝ)
    (hclock : HasDerivAt clock ((-Complex.I / (ℏ : ℂ)) • HC (clock t)) t) :
    HasDerivAt (fun s => Q (clock s))
      ((-Complex.I / (ℏ : ℂ)) • HS (Q (clock t))) t := by
  have hd := (conjugateLinearReal Q).hasFDerivAt.comp_hasDerivAt t hclock
  have hs : Q (HC (clock t)) = -HS (Q (clock t)) :=
    eq_neg_of_add_eq_zero_left (hstationary (clock t))
  convert hd using 1
  change (-Complex.I / (ℏ : ℂ)) • HS (Q (clock t)) =
    Q ((-Complex.I / (ℏ : ℂ)) • HC (clock t))
  rw [map_smulₛₗ, hs]
  simp [Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_div]

theorem continuous_page_wootters_schrodinger (Q : C →L⋆[ℂ] S)
    (HC : C →ₗ[ℂ] C) (HS : S →ₗ[ℂ] S)
    (hstationary : ∀ x, Q (HC x) + HS (Q x) = 0)
    (ℏ : ℝ) (hℏ : ℏ ≠ 0) (clock : ℝ → C) (t : ℝ)
    (hclock : HasDerivAt clock ((-Complex.I / (ℏ : ℂ)) • HC (clock t)) t) :
    (Complex.I * (ℏ : ℂ)) • deriv (fun s => Q (clock s)) t = HS (Q (clock t)) := by
  rw [(continuous_page_wootters_hasDerivAt Q HC HS hstationary ℏ clock t hclock).deriv,
    smul_smul]
  have hh : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hc : (Complex.I * (ℏ : ℂ)) * (-Complex.I / (ℏ : ℂ)) = 1 := by
    field_simp [hh] <;> ring_nf <;> simp [Complex.I_sq]
  rw [hc, one_smul]

/-- For bounded clock Hamiltonians the trajectory and its derivative are both
constructed from the exponential, even in infinite-dimensional Hilbert space. -/
theorem continuous_page_wootters_exponential [CompleteSpace C]
    (Q : C →L⋆[ℂ] S) (HC : C →L[ℂ] C) (HS : S →ₗ[ℂ] S)
    (hstationary : ∀ x, Q (HC x) + HS (Q x) = 0)
    (ℏ : ℝ) (hℏ : ℏ ≠ 0) (c₀ : C) (t : ℝ) :
    (Complex.I * (ℏ : ℂ)) • deriv
      (fun s => Q (unitaryEvolution ((ℏ : ℂ)⁻¹ • HC) s c₀)) t =
        HS (Q (unitaryEvolution ((ℏ : ℂ)⁻¹ • HC) t c₀)) := by
  apply continuous_page_wootters_schrodinger Q HC.toLinearMap HS hstationary ℏ hℏ
  convert unitaryState_hasDerivAt ((ℏ : ℂ)⁻¹ • HC) c₀ t using 1
  simp only [ContinuousLinearMap.smul_apply, div_eq_mul_inv, mul_smul]
  rfl

end
end TongWorld
