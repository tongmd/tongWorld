import TongWorld.MultiplicationDynamics
import TongWorld.UnboundedSpectralDomains

/-! # The self-adjoint operator of an arbitrary real measurable energy

The domain consists exactly of L² vectors whose product with the energy is in L².
Both imaginary resolvents are explicitly constructed, so density and equality
with the Hilbert-space partial adjoint are conclusions.
-/
namespace TongWorld
open MeasureTheory
open scoped ENNReal InnerProductSpace LinearPMap
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (h : X → ℝ) (hh : Measurable h)

def energyDomain : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | MemLp (fun x => (h x : ℂ) * f x) 2 μ}
  zero_mem' := by
    apply (MemLp.zero : MemLp (fun _ : X => (0 : ℂ)) 2 μ).ae_eq
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    change (0 : ℂ) = (h x : ℂ) * (0 : Lp ℂ 2 μ) x
    rw [hx]
    simp
  add_mem' := by
    intro f g hf hg
    apply (hf.add hg).ae_eq
    filter_upwards [Lp.coeFn_add f g] with x hx
    change (h x : ℂ)*f x+(h x : ℂ)*g x = (h x : ℂ)*(f+g) x
    rw [hx]
    simp only [Pi.add_apply, mul_add]
  smul_mem' := by
    intro c f hf
    apply (hf.const_smul c).ae_eq
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp [hx, mul_left_comm, mul_comm, mul_assoc]

def energyOperator : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ where
  domain := energyDomain μ h
  toFun :=
    { toFun := fun f => f.property.toLp (fun x => (h x : ℂ) * f.val x)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (f+g).property,
          MemLp.coeFn_toLp f.property, MemLp.coeFn_toLp g.property,
          Lp.coeFn_add f.val g.val,
          Lp.coeFn_add (f.property.toLp _) (g.property.toLp _)] with x hfg hf hg ha hb
        simp only [Submodule.coe_add] at hfg ⊢
        rw [hfg, hb]
        simp only [Pi.add_apply]
        rw [hf, hg, ha]
        simp only [Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (c • f).property,
          MemLp.coeFn_toLp f.property, Lp.coeFn_smul c f.val,
          Lp.coeFn_smul c (f.property.toLp _)] with x hcf hf ha hb
        simp only [Submodule.coe_smul, RingHom.id_apply] at hcf ⊢
        rw [hcf, hb]
        simp only [Pi.smul_apply]
        rw [hf, ha]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }

theorem energyOperator_ae (f : (energyOperator μ h).domain) :
    energyOperator μ h f =ᵐ[μ] fun x => (h x : ℂ) * f.val x :=
  MemLp.coeFn_toLp f.property

theorem energyOperator_symmetric :
    (energyOperator μ h).IsFormalAdjoint (energyOperator μ h) := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [energyOperator_ae μ h f, energyOperator_ae μ h g] with x hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem imaginary_shift_bounds (r ε : ℝ) (hε : ε^2 = 1) :
    1 ≤ ‖(r : ℂ) + (ε : ℂ)*Complex.I‖ ∧
      ‖(r : ℂ)‖ ≤ ‖(r : ℂ) + (ε : ℂ)*Complex.I‖ := by
  have hn : ‖(r : ℂ) + (ε : ℂ)*Complex.I‖^2 = r^2+1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    nlinarith
  have hr : ‖(r : ℂ)‖^2 = r^2 := by simp [Complex.norm_real, sq_abs]
  constructor <;> nlinarith [norm_nonneg ((r : ℂ)+(ε : ℂ)*Complex.I),
    norm_nonneg (r : ℂ), sq_nonneg r]

theorem imaginary_shift_ne_zero (r ε : ℝ) (hε : ε^2 = 1) :
    (r : ℂ)+(ε : ℂ)*Complex.I ≠ 0 := by
  have hn := (imaginary_shift_bounds r ε hε).1
  intro hz
  rw [hz, norm_zero] at hn
  norm_num at hn

theorem boundedMultiplier_memLp (k : X → ℂ) (hk : Measurable k)
    (hb : ∀ x, ‖k x‖ ≤ 1) (f : Lp ℂ 2 μ) :
    MemLp (fun x => k x * f x) 2 μ := by
  apply (Lp.memLp f).of_le (hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards with x
  change ‖k x * f x‖ ≤ ‖f x‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

def energyResolvent (ε : ℝ) (hε : ε^2 = 1) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (boundedMultiplier_memLp μ (fun x => ((h x : ℂ)+(ε : ℂ)*Complex.I)⁻¹)
    (by fun_prop) (fun x => by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (imaginary_shift_bounds (h x) ε hε).1) f).toLp _

theorem energyResolvent_ae (ε : ℝ) (hε : ε^2 = 1) (f : Lp ℂ 2 μ) :
    energyResolvent μ h hh ε hε f =ᵐ[μ]
      fun x => ((h x : ℂ)+(ε : ℂ)*Complex.I)⁻¹ * f x :=
  MemLp.coeFn_toLp _

theorem energyResolvent_mem_domain (ε : ℝ) (hε : ε^2 = 1) (f : Lp ℂ 2 μ) :
    energyResolvent μ h hh ε hε f ∈ (energyOperator μ h).domain := by
  have hm := boundedMultiplier_memLp μ
    (fun x => (h x : ℂ)*((h x : ℂ)+(ε : ℂ)*Complex.I)⁻¹)
    (by fun_prop) (fun x => by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact (div_le_one (lt_of_lt_of_le zero_lt_one
        (imaginary_shift_bounds (h x) ε hε).1)).mpr
          (imaginary_shift_bounds (h x) ε hε).2) f
  apply hm.ae_eq
  filter_upwards [energyResolvent_ae μ h hh ε hε f] with x hx
  rw [hx]
  exact mul_assoc _ _ _

include hh in
theorem energyOperator_shift_onto (ε : ℝ) (hε : ε^2 = 1) :
    Function.Surjective (fun f : (energyOperator μ h).domain =>
      energyOperator μ h f + ((ε : ℂ)*Complex.I) • (f : Lp ℂ 2 μ)) := by
  intro g
  let f := energyResolvent μ h hh ε hε g
  let f' : (energyOperator μ h).domain := ⟨f, energyResolvent_mem_domain μ h hh ε hε g⟩
  refine ⟨f', ?_⟩
  apply Lp.ext
  filter_upwards [energyOperator_ae μ h f', energyResolvent_ae μ h hh ε hε g,
    Lp.coeFn_add (energyOperator μ h f') (((ε : ℂ)*Complex.I) • f),
    Lp.coeFn_smul ((ε : ℂ)*Complex.I) f] with x hH hf ha hs
  rw [ha]
  simp only [Pi.add_apply]
  rw [hH, hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  change (h x : ℂ)*f x + ((ε : ℂ)*Complex.I)*f x = g x
  change f x = _ at hf
  rw [hf, ← add_mul, ← mul_assoc, mul_inv_cancel₀
    (imaginary_shift_ne_zero (h x) ε hε), one_mul]

include hh in
/-- Actual self-adjointness of the maximal real multiplication operator. -/
theorem energyOperator_selfAdjoint : IsSelfAdjoint (energyOperator μ h) := by
  apply selfAdjoint_of_symmetric_resolvents _ (energyOperator_symmetric μ h)
  · simpa using energyOperator_shift_onto μ h hh 1 (by norm_num)
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_smul,
      ← sub_eq_add_neg] using energyOperator_shift_onto μ h hh (-1) (by norm_num)

include hh in
theorem energyDomain_dense : Dense ((energyOperator μ h).domain : Set (Lp ℂ 2 μ)) :=
  (energyOperator_selfAdjoint μ h hh).dense_domain

end
end TongWorld
