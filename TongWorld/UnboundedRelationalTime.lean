import TongWorld.ContinuousRelationalTime
import TongWorld.UnboundedSpectralDomains

/-! # Relational differentiation with explicit partial-operator domains

The Hamiltonians may be unbounded. The conditioning map is continuous and
conjugate-linear; the stationary constraint and domain mapping are imposed on
the clock Hamiltonian's domain. Clock differentiation is in the ambient Hilbert
norm, with its domain membership supplied separately.
-/
namespace TongWorld
open scoped LinearPMap
noncomputable section
variable {C S : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The exact domain-aware Page–Wootters implication. -/
theorem partial_page_wootters_hasDerivAt (Q : C →L⋆[ℂ] S)
    (HC : C →ₗ.[ℂ] C) (HS : S →ₗ.[ℂ] S)
    (hdom : ∀ c : HC.domain, Q c.val ∈ HS.domain)
    (hstationary : ∀ c : HC.domain, Q (HC c) + HS ⟨Q c.val,hdom c⟩ = 0)
    (clock : ℝ → C) (hc : ∀ t, clock t ∈ HC.domain) (t : ℝ)
    (hclock : HasDerivAt clock (-Complex.I • HC ⟨clock t,hc t⟩) t) :
    HasDerivAt (fun s => Q (clock s))
      (-Complex.I • HS ⟨Q (clock t),hdom ⟨clock t,hc t⟩⟩) t := by
  have hd := (conjugateLinearReal Q).hasFDerivAt.comp_hasDerivAt t hclock
  have hs : Q (HC ⟨clock t,hc t⟩) = -HS ⟨Q (clock t),hdom ⟨clock t,hc t⟩⟩ :=
    eq_neg_of_add_eq_zero_left (hstationary ⟨clock t,hc t⟩)
  convert hd using 1
  change (-Complex.I) • HS ⟨Q (clock t),hdom ⟨clock t,hc t⟩⟩ =
    Q ((-Complex.I) • HC ⟨clock t,hc t⟩)
  rw [map_smulₛₗ,hs]
  simp [Complex.star_def,Complex.conj_I,smul_neg,neg_smul]

theorem partial_page_wootters_schrodinger (Q : C →L⋆[ℂ] S)
    (HC : C →ₗ.[ℂ] C) (HS : S →ₗ.[ℂ] S)
    (hdom : ∀ c : HC.domain, Q c.val ∈ HS.domain)
    (hstationary : ∀ c : HC.domain, Q (HC c) + HS ⟨Q c.val,hdom c⟩ = 0)
    (clock : ℝ → C) (hc : ∀ t, clock t ∈ HC.domain) (t : ℝ)
    (hclock : HasDerivAt clock (-Complex.I • HC ⟨clock t,hc t⟩) t) :
    Complex.I • deriv (fun s => Q (clock s)) t =
      HS ⟨Q (clock t),hdom ⟨clock t,hc t⟩⟩ := by
  rw [(partial_page_wootters_hasDerivAt Q HC HS hdom hstationary clock hc t hclock).deriv,
    smul_smul]
  simp [Complex.I_sq]

/-- The partial-domain identity with an arbitrary nonzero Planck scale. -/
theorem partial_page_wootters_planck (Q : C →L⋆[ℂ] S)
    (HC : C →ₗ.[ℂ] C) (HS : S →ₗ.[ℂ] S)
    (hdom : ∀ c : HC.domain, Q c.val ∈ HS.domain)
    (hstationary : ∀ c : HC.domain, Q (HC c) + HS ⟨Q c.val,hdom c⟩ = 0)
    (ℏ : ℝ) (hℏ : ℏ ≠ 0) (clock : ℝ → C) (hc : ∀ t, clock t ∈ HC.domain) (t : ℝ)
    (hclock : HasDerivAt clock ((-Complex.I / (ℏ : ℂ)) • HC ⟨clock t,hc t⟩) t) :
    (Complex.I * (ℏ : ℂ)) • deriv (fun s => Q (clock s)) t =
      HS ⟨Q (clock t),hdom ⟨clock t,hc t⟩⟩ := by
  have hd := (conjugateLinearReal Q).hasFDerivAt.comp_hasDerivAt t hclock
  have hs : Q (HC ⟨clock t,hc t⟩) = -HS ⟨Q (clock t),hdom ⟨clock t,hc t⟩⟩ :=
    eq_neg_of_add_eq_zero_left (hstationary ⟨clock t,hc t⟩)
  have hder : HasDerivAt (fun s => Q (clock s))
      ((-Complex.I / (ℏ : ℂ)) • HS ⟨Q (clock t),hdom ⟨clock t,hc t⟩⟩) t := by
    convert hd using 1
    change (-Complex.I / (ℏ : ℂ)) • HS ⟨Q (clock t),hdom ⟨clock t,hc t⟩⟩ =
      Q ((-Complex.I / (ℏ : ℂ)) • HC ⟨clock t,hc t⟩)
    rw [map_smulₛₗ,hs]
    simp [Complex.star_def,Complex.conj_I,smul_neg,neg_smul,neg_div]
  rw [hder.deriv,smul_smul]
  have hcℏ : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have he : (Complex.I*(ℏ : ℂ))*(-Complex.I/(ℏ : ℂ)) = 1 := by
    field_simp [hcℏ] <;> ring_nf <;> simp [Complex.I_sq]
  rw [he,one_smul]

end
end TongWorld
