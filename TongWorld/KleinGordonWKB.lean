import TongWorld.MultidimensionalFields

/-! # Klein–Gordon amplitude-phase expansion and its semiclassical limit

The wave operator uses actual coordinate-restriction derivatives in arbitrary
finite dimension. Constant signature weights include Minkowski space. The
scaled residual has an exact polynomial expansion, from which the eikonal
limit follows without postulating a leading-order coefficient. -/
namespace TongWorld
open Filter
open scoped BigOperators Topology

noncomputable def coordinateWaveOperator {I F : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : I → ℝ) (f : (I → ℝ) → F) (x : I → ℝ) : F :=
  ∑ i, σ i • coordinateDeriv₂ f i x

noncomputable def kleinGordonResidual {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I → ℝ) (h m : ℝ) (ψ : (I → ℝ) → ℂ) (x : I → ℝ) : ℂ :=
  coordinateWaveOperator σ ψ x + (m : ℂ) ^ 2 / (h : ℂ) ^ 2 * ψ x

noncomputable def phaseMetricSquare {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I → ℝ) (S : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, σ i * coordinateDeriv S i x ^ 2

noncomputable def wkbTransport {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I → ℝ) (R S : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, σ i * (2 * coordinateDeriv R i x * coordinateDeriv S i x +
    R x * coordinateDeriv₂ S i x)

/-- Exact, finite-dimensional WKB identity for the actual Klein–Gordon
operator. The remainder is explicitly quadratic in the semiclassical scale. -/
theorem kleinGordon_scaled_polar_identity {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I → ℝ) (h m : ℝ) (R S : (I → ℝ) → ℝ) (x : I → ℝ) (hh : h ≠ 0)
    (hR : ∀ i, Differentiable ℝ (fun r => R (Function.update x i r)))
    (hS : ∀ i, Differentiable ℝ (fun r => S (Function.update x i r)))
    (hR₂ : ∀ i, Differentiable ℝ (deriv (fun r => R (Function.update x i r))))
    (hS₂ : ∀ i, Differentiable ℝ (deriv (fun r => S (Function.update x i r)))) :
    (h : ℂ) ^ 2 * kleinGordonResidual σ h m (polarField h R S) x /
        Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ)) =
      Complex.ofReal (R x * (m ^ 2 - phaseMetricSquare σ S x)) +
        Complex.I * (h : ℂ) * Complex.ofReal (wkbTransport σ R S x) +
        (h : ℂ) ^ 2 * Complex.ofReal (coordinateWaveOperator σ R x) := by
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  let e := Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ))
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hp (i : I) : (h : ℂ) ^ 2 * ((σ i : ℂ) * coordinateDeriv₂ (polarField h R S) i x) / e =
      -(R x : ℂ) * Complex.ofReal (σ i * coordinateDeriv S i x ^ 2) +
        Complex.I * (h : ℂ) * Complex.ofReal (σ i *
          (2 * coordinateDeriv R i x * coordinateDeriv S i x + R x * coordinateDeriv₂ S i x)) +
        (h : ℂ) ^ 2 * Complex.ofReal (σ i * coordinateDeriv₂ R i x) := by
    rw [polarField_coordinate_second h R S i x (hR i) (hS i) (hR₂ i) (hS₂ i)]
    change (h : ℂ)^2 * ((σ i : ℂ) * (e * _)) / e = _
    push_cast
    field_simp (discharger := simp_all) [hhc, he]
    ring
  unfold kleinGordonResidual coordinateWaveOperator
  simp only [Complex.real_smul, smul_eq_mul]
  rw [mul_add, add_div, Finset.mul_sum, Finset.sum_div]
  dsimp [e] at hp
  simp_rw [hp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
  unfold phaseMetricSquare wkbTransport
  change _ + (h : ℂ)^2 * ((m : ℂ)^2 / (h : ℂ)^2 * ((R x : ℂ) * e)) / e = _
  push_cast
  field_simp (discharger := simp_all) [hhc, he]
  ring

/-- The exact differential identity implies the actual punctured
semiclassical limit of the dephased, scaled Klein–Gordon residual. -/
theorem kleinGordon_wkb_limit {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I → ℝ) (m : ℝ) (R S : (I → ℝ) → ℝ) (x : I → ℝ)
    (hR : ∀ i, Differentiable ℝ (fun r => R (Function.update x i r)))
    (hS : ∀ i, Differentiable ℝ (fun r => S (Function.update x i r)))
    (hR₂ : ∀ i, Differentiable ℝ (deriv (fun r => R (Function.update x i r))))
    (hS₂ : ∀ i, Differentiable ℝ (deriv (fun r => S (Function.update x i r)))) :
    Tendsto (fun h : ℝ => (h : ℂ)^2 * kleinGordonResidual σ h m (polarField h R S) x /
      Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ))) (𝓝[≠] 0)
      (𝓝 (Complex.ofReal (R x * (m^2 - phaseMetricSquare σ S x)))) := by
  have hc : Continuous (fun h : ℝ => Complex.ofReal (R x * (m^2 - phaseMetricSquare σ S x)) +
      Complex.I * (h : ℂ) * Complex.ofReal (wkbTransport σ R S x) +
      (h : ℂ)^2 * Complex.ofReal (coordinateWaveOperator σ R x)) := by fun_prop
  have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_pow (by omega : 2 ≠ 0), add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
  exact (kleinGordon_scaled_polar_identity σ h m R S x hn hR hS hR₂ hS₂).symm

/-- A vanishing leading scaled residual forces the relativistic
Hamilton–Jacobi/eikonal equation on every nonzero-amplitude patch. -/
theorem kleinGordon_eikonal_of_small_residual {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I → ℝ) (m : ℝ) (R S : (I → ℝ) → ℝ) (x : I → ℝ) (hRx : R x ≠ 0)
    (hR : ∀ i, Differentiable ℝ (fun r => R (Function.update x i r)))
    (hS : ∀ i, Differentiable ℝ (fun r => S (Function.update x i r)))
    (hR₂ : ∀ i, Differentiable ℝ (deriv (fun r => R (Function.update x i r))))
    (hS₂ : ∀ i, Differentiable ℝ (deriv (fun r => S (Function.update x i r))))
    (hsmall : Tendsto (fun h : ℝ => (h : ℂ)^2 * kleinGordonResidual σ h m (polarField h R S) x /
      Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ))) (𝓝[≠] 0) (𝓝 0)) :
    phaseMetricSquare σ S x = m^2 := by
  have he := tendsto_nhds_unique (kleinGordon_wkb_limit σ m R S x hR hS hR₂ hS₂) hsmall
  have hz : R x * (m^2 - phaseMetricSquare σ S x) = 0 := by exact_mod_cast he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hRx)).symm

end TongWorld
