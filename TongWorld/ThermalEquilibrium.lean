import TongWorld.ThermalOperator

/-! # Identifiability of Gibbs temperature and the static redshift relation

The local/global Hamiltonian redshift and equality of equilibrium states are
explicit physical inputs. The inverse-temperature relation is derived from
the actual logarithm, not assumed. A scalar Hamiltonian cannot identify temperature.
-/
namespace TongWorld
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem gibbs_temperature_identifiable (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (hscalar : ∀ r : ℝ, H ≠ r • (1 : E →L[ℂ] E))
    (β γ Z W : ℝ) (hZ : 0 < Z) (hW : 0 < W)
    (heq : gibbsOperator β Z H = gibbsOperator γ W H) : β = γ := by
  have h := congrArg (fun A : E →L[ℂ] E => -CFC.log A) heq
  dsimp only at h
  have hβ : -CFC.log (gibbsOperator β Z H) =
      β • H + Real.log Z • (1 : E →L[ℂ] E) := gibbs_modular_generator β Z hZ H hH
  have hγ : -CFC.log (gibbsOperator γ W H) =
      γ • H + Real.log W • (1 : E →L[ℂ] E) := gibbs_modular_generator γ W hW H hH
  rw [hβ, hγ] at h
  by_contra hne
  have hd : β - γ ≠ 0 := sub_ne_zero.mpr hne
  have he : (β-γ) • H = (Real.log W-Real.log Z) • (1 : E →L[ℂ] E) := by
    rw [sub_smul, sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using h)
  have hs := congrArg (fun A : E →L[ℂ] E => (β-γ)⁻¹ • A) he
  dsimp only at hs
  rw [smul_smul, inv_mul_cancel₀ hd, one_smul, smul_smul] at hs
  exact hscalar _ hs

theorem gibbs_redshift (H : E →L[ℂ] E) (β Z χ : ℝ) :
    gibbsOperator β Z (χ • H) = gibbsOperator (β*χ) Z H := by
  unfold gibbsOperator
  congr 2
  rw [smul_smul, neg_mul]

/-- The Tolman inverse-temperature scaling follows from equilibrium and
the declared static Hamiltonian redshift, for a nontrivial energy spectrum. -/
theorem equilibrium_inverse_temperature_redshift
    (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (hscalar : ∀ r : ℝ, H ≠ r • (1 : E →L[ℂ] E))
    (βlocal βglobal Zlocal Zglobal χ : ℝ)
    (hZlocal : 0 < Zlocal) (hZglobal : 0 < Zglobal)
    (heq : gibbsOperator βlocal Zlocal H =
      gibbsOperator βglobal Zglobal (χ • H)) :
    βlocal = βglobal * χ := by
  rw [gibbs_redshift] at heq
  exact gibbs_temperature_identifiable H hH hscalar _ _ _ _ hZlocal hZglobal heq

theorem equilibrium_temperature_redshift
    (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (hscalar : ∀ r : ℝ, H ≠ r • (1 : E →L[ℂ] E))
    (βlocal βglobal Zlocal Zglobal χ : ℝ)
    (hβ : 0 < βglobal) (hχ : 0 < χ)
    (hZlocal : 0 < Zlocal) (hZglobal : 0 < Zglobal)
    (heq : gibbsOperator βlocal Zlocal H =
      gibbsOperator βglobal Zglobal (χ • H)) :
    (1 / βlocal) * χ = 1 / βglobal := by
  rw [equilibrium_inverse_temperature_redshift H hH hscalar
    βlocal βglobal Zlocal Zglobal χ hZlocal hZglobal heq]
  field_simp [hβ.ne', hχ.ne']
  ring

end
end TongWorld
