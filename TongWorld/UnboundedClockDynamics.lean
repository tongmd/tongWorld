import TongWorld.UnboundedRelationalTime
import TongWorld.EnergyGeneratorDerivative

/-! # Domain-aware relational evolution from an actual unbounded clock group -/
namespace TongWorld
open MeasureTheory
open scoped ENNReal LinearPMap
noncomputable section
variable {X S : Type*} [MeasurableSpace X] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (μ : Measure X) (h : X → ℝ) (hh : Measurable h)

/-- Rescaling the actual spectral unitary group gives the clock derivative
with the physical Planck scale, on its invariant maximal Hamiltonian domain. -/
theorem spectralClock_hasDerivAt (ℏ : ℝ) (c₀ : (energyOperator μ h).domain) (t : ℝ) :
    HasDerivAt (fun s => energyAction μ h hh (s/ℏ) c₀.val)
      ((-Complex.I/(ℏ : ℂ)) • energyOperator μ h
        ⟨energyAction μ h hh (t/ℏ) c₀.val,energyAction_mem_domain μ h hh (t/ℏ) c₀⟩) t := by
  have hd := (energyAction_hasDerivAt μ h hh (t/ℏ) c₀).scomp
    (h := fun s : ℝ => s/ℏ) t ((hasDerivAt_id t).div_const ℏ)
  convert hd using 1
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_inv,RCLike.ofReal_inv,one_div,div_eq_mul_inv,mul_comm,mul_one]
  congr 1
  change (ℏ : ℂ)⁻¹ * -Complex.I = -Complex.I * (ℏ : ℂ)⁻¹
  ring

/-- Complete unbounded-clock Page–Wootters implication. The clock is the
constructed unitary evolution and its differential equation is proved above. -/
theorem partial_page_wootters_spectral_clock (Q : Lp ℂ 2 μ →L⋆[ℂ] S)
    (HS : S →ₗ.[ℂ] S)
    (hdom : ∀ c : (energyOperator μ h).domain, Q c.val ∈ HS.domain)
    (hstationary : ∀ c : (energyOperator μ h).domain,
      Q (energyOperator μ h c) + HS ⟨Q c.val,hdom c⟩ = 0)
    (ℏ : ℝ) (hℏ : ℏ ≠ 0) (c₀ : (energyOperator μ h).domain) (t : ℝ) :
    (Complex.I*(ℏ : ℂ)) • deriv (fun s => Q (energyAction μ h hh (s/ℏ) c₀.val)) t =
      HS ⟨Q (energyAction μ h hh (t/ℏ) c₀.val),
        hdom ⟨energyAction μ h hh (t/ℏ) c₀.val,energyAction_mem_domain μ h hh (t/ℏ) c₀⟩⟩ :=
  partial_page_wootters_planck Q (energyOperator μ h) HS hdom hstationary ℏ hℏ
    (fun s => energyAction μ h hh (s/ℏ) c₀.val)
    (fun s => energyAction_mem_domain μ h hh (s/ℏ) c₀) t
    (spectralClock_hasDerivAt μ h hh ℏ c₀ t)

end
end TongWorld
