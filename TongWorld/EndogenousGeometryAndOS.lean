import TongWorld.ObserverReflectionPositivity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Quotient.Basic

namespace TongWorld

open Matrix Filter Set
open scoped Matrix Topology BigOperators ComplexOrder

noncomputable section

theorem permutation_invariant_matrix_form {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ (σ : Equiv.Perm (Fin n)) i j, C (σ i) (σ j) = C i j) :
    ∃ a c : ℝ, ∀ i j, C i j = if i = j then a else c := by
  classical
  have hd (i k : Fin n) : C i i = C k k := by
    simpa using (hC (Equiv.swap i k) i i).symm
  have ho (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) : C i j = C k l := by
    let σ := Equiv.swap i k
    have hσ : σ i = k := Equiv.swap_apply_left i k
    have hj : σ j ≠ k := by
      rw [← hσ]
      exact σ.injective.ne hij.symm
    let τ := Equiv.swap (σ j) l
    have hk : τ k = k := Equiv.swap_apply_of_ne_of_ne hj.symm hkl
    have hτ : τ (σ j) = l := Equiv.swap_apply_left _ _
    simpa only [Equiv.trans_apply, hσ, hk, hτ] using (hC (σ.trans τ) i j).symm
  by_cases h : ∃ p : Fin n × Fin n, p.1 ≠ p.2
  · obtain ⟨⟨i, j⟩, hij⟩ := h
    refine ⟨C i i, C i j, fun k l => ?_⟩
    split_ifs with hkl
    · subst l
      exact hd k i
    · exact ho k l i j hkl hij
  · by_cases hn : Nonempty (Fin n)
    · obtain ⟨i⟩ := hn
      refine ⟨C i i, 0, fun k l => ?_⟩
      have he : k = l := by by_contra hn; exact h ⟨(k,l), hn⟩
      subst l
      simpa using hd k i
    · exact ⟨0, 0, fun i _ => (hn ⟨i⟩).elim⟩

theorem permutation_invariant_zero_sum_variance_flat {n : ℕ} {a c : ℝ}
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ i j, C i j = if i = j then a else c)
    (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    dotProduct v (C *ᵥ v) = (a - c) * ∑ i, (v i)^2 := by
  have hm (i : Fin n) : (C *ᵥ v) i = (a - c) * v i := by
    simp only [mulVec, dotProduct, hC]
    have he (j : Fin n) : (if i = j then a else c) * v j =
        (if i = j then (a - c) * v j else 0) + c * v j := by
      split_ifs <;> ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_zero, add_zero]
    simp [Finset.sum_ite_eq']
  simp only [dotProduct, hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The drift with invariant density proportional to ρ². -/
def fokkerPlanckOp (ρ f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(deriv (deriv f) θ + 2 * (deriv ρ θ / ρ θ) * deriv f θ)

/-- The reversible generator for the density ρ and reference Lebesgue measure. -/
def reversibleDensityOp (ρ f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(deriv (deriv f) θ + (deriv ρ θ / ρ θ) * deriv f θ)

def schrodingerOp (V ψ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -deriv (deriv ψ) θ + V θ * ψ θ

/-- Conjugation by √ρ adds (√ρ)″ / √ρ to the Schrödinger operator. -/
def wittenPotential (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  deriv (deriv ρ) θ / (2 * ρ θ) - (deriv ρ θ)^2 / (4 * (ρ θ)^2)

private theorem sqrt_density_derivatives {ρ : ℝ → ℝ} (hp : ∀ x, 0 < ρ x)
    (hρ : Differentiable ℝ ρ) (hρ' : Differentiable ℝ (deriv ρ)) (x : ℝ) :
    deriv (fun x => Real.sqrt (ρ x)) x = deriv ρ x / (2 * Real.sqrt (ρ x)) ∧
    deriv (deriv (fun x => Real.sqrt (ρ x))) x =
      deriv (deriv ρ) x / (2 * Real.sqrt (ρ x)) -
        deriv ρ x ^ 2 / (4 * Real.sqrt (ρ x) ^ 3) := by
  have hs (y : ℝ) : HasDerivAt (fun x => Real.sqrt (ρ x))
      (deriv ρ y / (2 * Real.sqrt (ρ y))) y :=
    (hρ y).hasDerivAt.sqrt (hp y).ne'
  refine ⟨(hs x).deriv, ?_⟩
  simp_rw [(funext fun y => (hs y).deriv)]
  have hx : 0 < Real.sqrt (ρ x) := Real.sqrt_pos.mpr (hp x)
  rw [((hρ' x).hasDerivAt.div ((hs x).const_mul 2) (by positivity)).deriv]
  field_simp [hx.ne']
  ring

theorem witten_schrodinger_similarity_identity {ρ f : ℝ → ℝ} (hp : ∀ x, 0 < ρ x)
    (hρ : Differentiable ℝ ρ) (hρ' : Differentiable ℝ (deriv ρ))
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) (x : ℝ) :
    Real.sqrt (ρ x) * reversibleDensityOp ρ f x =
      schrodingerOp (wittenPotential ρ) (fun x => Real.sqrt (ρ x) * f x) x := by
  let s := fun x => Real.sqrt (ρ x)
  have hs (y : ℝ) : DifferentiableAt ℝ s y := (hρ y).sqrt (hp y).ne'
  have hsd (y : ℝ) : DifferentiableAt ℝ (deriv s) y := by
    simp_rw [show deriv s = fun y => deriv ρ y / (2 * Real.sqrt (ρ y)) from
      funext fun y => (sqrt_density_derivatives hp hρ hρ' y).1]
    have hsy : 0 < s y := Real.sqrt_pos.mpr (hp y)
    exact (hρ' y).div ((hs y).const_mul 2) (by change 2 * s y ≠ 0; positivity)
  have he : deriv (fun y => s y * f y) = fun y => deriv s y * f y + s y * deriv f y :=
    funext fun y => ((hs y).hasDerivAt.mul (hf y).hasDerivAt).deriv
  change s x * reversibleDensityOp ρ f x =
    schrodingerOp (wittenPotential ρ) (fun y => s y * f y) x
  rw [schrodingerOp, he, (((hsd x).hasDerivAt.mul (hf x).hasDerivAt).add
    ((hs x).hasDerivAt.mul (hf' x).hasDerivAt)).deriv]
  obtain ⟨h₁, h₂⟩ := sqrt_density_derivatives hp hρ hρ' x
  change deriv s x = _ at h₁
  change deriv (deriv s) x = _ at h₂
  rw [h₁, h₂, reversibleDensityOp, wittenPotential]
  have hsq : s x ^ 2 = ρ x := Real.sq_sqrt (hp x).le
  have hs₀ : 0 < s x := Real.sqrt_pos.mpr (hp x)
  change _ at hsq
  dsimp only [s] at *
  rw [← hsq]
  field_simp
  ring

theorem fokker_planck_schrodinger_similarity_identity {ρ f : ℝ → ℝ}
    (hp : ∀ x, 0 < ρ x) (hρ : Differentiable ℝ ρ) (hρ' : Differentiable ℝ (deriv ρ))
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) (x : ℝ) :
    ρ x * fokkerPlanckOp ρ f x =
      schrodingerOp (fun x => deriv (deriv ρ) x / ρ x) (fun x => ρ x * f x) x := by
  have he : deriv (fun y => ρ y * f y) = fun y => deriv ρ y * f y + ρ y * deriv f y :=
    funext fun y => ((hρ y).hasDerivAt.mul (hf y).hasDerivAt).deriv
  rw [schrodingerOp, he, (((hρ' x).hasDerivAt.mul (hf x).hasDerivAt).add
    ((hρ x).hasDerivAt.mul (hf' x).hasDerivAt)).deriv, fokkerPlanckOp]
  field_simp [(hp x).ne']
  ring

def vonMisesDensity (h θ : ℝ) : ℝ := Real.exp (h * Real.cos θ) / besselI0 h

private theorem vonMises_pos (h x : ℝ) : 0 < vonMisesDensity h x :=
  div_pos (Real.exp_pos _) (zero_lt_one.trans_le (besselI0_ge_one h))

private theorem vonMises_deriv (h x : ℝ) :
    HasDerivAt (vonMisesDensity h) ((-h * Real.sin x) * vonMisesDensity h x) x := by
  convert (((Real.hasDerivAt_cos x).const_mul h).exp.div_const (besselI0 h)) using 1
  unfold vonMisesDensity
  ring

private theorem vonMises_deriv_deriv (h x : ℝ) :
    HasDerivAt (deriv (vonMisesDensity h))
      (((-h * Real.cos x) + (-h * Real.sin x)^2) * vonMisesDensity h x) x := by
  simp_rw [show deriv (vonMisesDensity h) = fun y => (-h * Real.sin y) * vonMisesDensity h y
    from funext fun y => (vonMises_deriv h y).deriv]
  convert (((Real.hasDerivAt_sin x).const_mul (-h)).mul (vonMises_deriv h x)) using 1
  ring

theorem crystallized_vonMises_witten_potential (h x : ℝ) :
    wittenPotential (vonMisesDensity h) x =
      (h ^ 2 / 4) * (Real.sin x)^2 - (h / 2) * Real.cos x := by
  rw [wittenPotential, (vonMises_deriv_deriv h x).deriv, (vonMises_deriv h x).deriv]
  field_simp [(vonMises_pos h x).ne']
  ring

theorem crystallized_witten_ground_state (h x : ℝ) :
    schrodingerOp (wittenPotential (vonMisesDensity h))
      (fun θ => Real.sqrt (vonMisesDensity h θ)) x = 0 := by
  have he := witten_schrodinger_similarity_identity (vonMises_pos h)
    (fun y => (vonMises_deriv h y).differentiableAt)
    (fun y => (vonMises_deriv_deriv h y).differentiableAt)
    (f := fun _ => 1) (differentiable_const _) (by simp) x
  simpa [reversibleDensityOp] using he.symm

/-- The opposite cosine sign does not annihilate the stated von Mises ground state. -/
theorem crystallized_opposite_sign_ground_state_counterexample {h : ℝ} (hh : 0 < h) :
    schrodingerOp (fun x => (h^2/4)*(Real.sin x)^2 + (h/2)*Real.cos x)
      (fun x => Real.sqrt (vonMisesDensity h x)) 0 ≠ 0 := by
  have hzero := crystallized_witten_ground_state h 0
  have hv := crystallized_vonMises_witten_potential h 0
  simp only [schrodingerOp, Real.sin_zero, Real.cos_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero, mul_one, zero_add, zero_sub] at *
  rw [hv] at hzero
  have hp := mul_pos hh (Real.sqrt_pos.mpr (vonMises_pos h 0))
  intro hz
  linarith only [hzero, hp, hz]

theorem heat_kernel_continuum_generator_on_fourier (k : ℕ) :
    Tendsto (fun ε : ℝ => (1 - Real.exp (-ε * (k : ℝ)^2)) / ε) (𝓝[>] 0) (𝓝 ((k : ℝ)^2)) := by
  have hd : HasDerivAt (fun ε : ℝ => 1 - Real.exp (-ε * (k : ℝ)^2)) ((k : ℝ)^2) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((((hasDerivAt_id (0 : ℝ)).neg).mul_const ((k : ℝ)^2)).exp)
  simpa [slope_fun_def_field] using ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ)))

section Observer

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem os_form_cauchy_schwarz {M : Matrix X X ℝ} (hM : M.PosSemidef) (f g : X → ℝ) :
    (dotProduct f (M *ᵥ g))^2 ≤ dotProduct f (M *ᵥ f) * dotProduct g (M *ᵥ g) := by
  obtain ⟨B, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hM
  have he (a c : X → ℝ) : dotProduct a ((Bᴴ * B) *ᵥ c) = dotProduct (B *ᵥ a) (B *ᵥ c) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  simp only [he]
  simpa only [dotProduct, ← pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B *ᵥ f) (B *ᵥ g))

def os_null_space_submodule {M : Matrix X X ℝ} (_ : M.PosSemidef) : Submodule ℝ (X → ℝ) :=
  LinearMap.ker M.mulVecLin

theorem mem_os_null_space_submodule {M : Matrix X X ℝ} (hM : M.PosSemidef) (f : X → ℝ) :
    f ∈ os_null_space_submodule hM ↔ dotProduct f (M *ᵥ f) = 0 := by
  simpa [os_null_space_submodule] using (hM.dotProduct_mulVec_zero_iff f).symm

private theorem os_form_symm {M : Matrix X X ℝ} (hM : M.PosSemidef) (f g : X → ℝ) :
    dotProduct f (M *ᵥ g) = dotProduct g (M *ᵥ f) := by
  have ht : Mᵀ = M := by simpa using hM.1.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]

abbrev osQuotient {M : Matrix X X ℝ} (hM : M.PosSemidef) :=
  (X → ℝ) ⧸ os_null_space_submodule hM

def osQuotientForm {M : Matrix X X ℝ} (hM : M.PosSemidef) (x y : osQuotient hM) : ℝ :=
  Quotient.liftOn₂' x y (fun f g => dotProduct f (M *ᵥ g)) (by
    intro f g f' g' hf hg
    have hker (u v : X → ℝ) (h : u - v ∈ os_null_space_submodule hM) :
        M *ᵥ u = M *ᵥ v := by
      have he := LinearMap.mem_ker.mp h
      rw [map_sub, sub_eq_zero] at he
      exact he
    have hf' := hker _ _ ((Submodule.quotientRel_def _).mp hf)
    have hg' := hker _ _ ((Submodule.quotientRel_def _).mp hg)
    change dotProduct f (M *ᵥ g) = dotProduct f' (M *ᵥ g')
    rw [hg', os_form_symm hM f g', hf', os_form_symm hM g' f'])

theorem os_quotient_pos_def {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    (∀ x y : osQuotient hM, osQuotientForm hM x y = osQuotientForm hM y x) ∧
    ∀ x : osQuotient hM, x ≠ 0 → 0 < osQuotientForm hM x x := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂' x y ?_
    exact os_form_symm hM
  · intro x
    refine Quotient.inductionOn' x fun f hf => ?_
    change 0 < dotProduct f (M *ᵥ f)
    have hn : 0 ≤ dotProduct f (M *ᵥ f) := by simpa using hM.2 f
    apply lt_of_le_of_ne hn
    intro hz
    exact hf ((Submodule.Quotient.mk_eq_zero _).mpr ((mem_os_null_space_submodule hM f).mpr hz.symm))

def localObserverTransfer (T : Matrix X X ℝ) (w : X → ℝ) : Matrix X X ℝ :=
  diagonal (fun i => Real.sqrt (w i)) * T * diagonal (fun i => Real.sqrt (w i))

theorem localObserverTransfer_apply (T : Matrix X X ℝ) (w : X → ℝ) (i j : X) :
    localObserverTransfer T w i j = Real.sqrt (w i) * T i j * Real.sqrt (w j) := by
  simp [localObserverTransfer, diagonal_mul, mul_diagonal]

theorem local_observer_transfer_psd {T : Matrix X X ℝ} (hT : T.PosSemidef) (w : X → ℝ) :
    (localObserverTransfer T w).PosSemidef := by
  simpa [localObserverTransfer] using
    hT.conjTranspose_mul_mul_same (diagonal (fun i => Real.sqrt (w i)))

theorem local_observer_transfer_complex_psd {T : Matrix X X ℝ} (hT : T.PosSemidef)
    (w : X → ℝ) : ((localObserverTransfer T w).map Complex.ofRealHom).PosSemidef := by
  obtain ⟨B, hB⟩ := posSemidef_iff_eq_transpose_mul_self.mp (local_observer_transfer_psd hT w)
  rw [hB, Matrix.map_mul (f := Complex.ofRealHom)]
  have he : Bᴴ.map Complex.ofRealHom = (B.map Complex.ofRealHom)ᴴ := by
    ext i j
    simp [conjTranspose_apply, Matrix.map_apply, Complex.star_def]
  rw [he]
  exact posSemidef_conjTranspose_mul_self _

theorem local_observer_semigroup_law {T : Matrix X X ℝ} (hT : T.PosSemidef) (w : X → ℝ)
    (k l : ℕ) :
    localObserverTransfer T w ^ (k+l) =
      localObserverTransfer T w ^ k * localObserverTransfer T w ^ l ∧
    (localObserverTransfer T w ^ k).PosSemidef :=
  ⟨pow_add _ _ _, (local_observer_transfer_psd hT w).pow _⟩

/-- The quotient form as a bilinear map. -/
def osQuotientBilinear {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    osQuotient hM →ₗ[ℝ] osQuotient hM →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (osQuotientForm hM) ?_ ?_ ?_ ?_
  · intro x y z
    induction x using Quotient.inductionOn'
    induction y using Quotient.inductionOn'
    induction z using Quotient.inductionOn'
    exact add_dotProduct _ _ _
  · intro c x y
    induction x using Quotient.inductionOn'
    induction y using Quotient.inductionOn'
    change dotProduct (c • _) _ = c * dotProduct _ _
    exact smul_dotProduct _ _ _
  · intro x y z
    induction x using Quotient.inductionOn'
    induction y using Quotient.inductionOn'
    induction z using Quotient.inductionOn'
    change dotProduct _ (M *ᵥ (_ + _)) = _
    rw [mulVec_add, dotProduct_add]
    rfl
  · intro c x y
    induction x using Quotient.inductionOn'
    induction y using Quotient.inductionOn'
    change dotProduct _ (M *ᵥ (c • _)) = _
    rw [mulVec_smul, dotProduct_smul]
    rfl

private def osQuotientCore {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    InnerProductSpace.Core ℝ (osQuotient hM) where
  inner := osQuotientForm hM
  conj_inner_symm x y := (os_quotient_pos_def hM).1 y x
  re_inner_nonneg x := by
    change 0 ≤ osQuotientForm hM x x
    by_cases hx : x = 0
    · subst x
      rw [← Submodule.Quotient.mk_zero (os_null_space_submodule hM)]
      change 0 ≤ dotProduct 0 (M *ᵥ 0)
      simp
    · exact ((os_quotient_pos_def hM).2 x hx).le
  add_left x y z := congrArg (fun l : osQuotient hM →ₗ[ℝ] ℝ => l z)
    ((osQuotientBilinear hM).map_add x y)
  smul_left x y r := congrArg (fun l : osQuotient hM →ₗ[ℝ] ℝ => l y)
    ((osQuotientBilinear hM).map_smul r x)
  definite x hz := by
    change osQuotientForm hM x x = 0 at hz
    exact Classical.byContradiction fun hx => (ne_of_gt ((os_quotient_pos_def hM).2 x hx)) hz

def osQuotientNorm {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    NormedAddCommGroup (osQuotient hM) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (osQuotientCore hM)

def osQuotientInnerProduct {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    @InnerProductSpace ℝ (osQuotient hM) _ (osQuotientNorm hM).toSeminormedAddCommGroup :=
  InnerProductSpace.ofCore (osQuotientCore hM)

theorem os_quotient_complete {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    @CompleteSpace (osQuotient hM) (osQuotientNorm hM).toUniformSpace := by
  letI : NormedAddCommGroup (osQuotient hM) := osQuotientNorm hM
  letI : SeminormedAddCommGroup (osQuotient hM) := (osQuotientNorm hM).toSeminormedAddCommGroup
  letI : InnerProductSpace ℝ (osQuotient hM) := osQuotientInnerProduct hM
  letI : MetricSpace (osQuotient hM) := (osQuotientNorm hM).toMetricSpace
  exact FiniteDimensional.complete ℝ (osQuotient hM)

private def spectralConjugate (Q : Matrix X X ℂ) (d : X → ℂ) : Matrix X X ℂ :=
  Q * diagonal d * Qᴴ

private theorem spectralConjugate_mul (Q : Matrix X X ℂ) (hQ : Qᴴ * Q = 1)
    (d e : X → ℂ) :
    spectralConjugate Q d * spectralConjugate Q e = spectralConjugate Q (d * e) := by
  unfold spectralConjugate
  calc
    _ = Q * (diagonal d * (Qᴴ * Q) * diagonal e) * Qᴴ := by simp only [mul_assoc]
    _ = _ := by rw [hQ, mul_one, diagonal_mul_diagonal']; rfl

private theorem spectralConjugate_star (Q : Matrix X X ℂ) (d : X → ℂ) :
    (spectralConjugate Q d)ᴴ = spectralConjugate Q (fun i => star (d i)) := by
  simp [spectralConjugate, conjTranspose_mul, diagonal_conjTranspose, mul_assoc]
  rfl

/-- The strictly positive transfer spectrum gives finite Hamiltonian energies. -/
theorem spectral_unitary_evolution_from_psd_transfer [Nonempty X]
    {T : Matrix X X ℂ} (hT : T.PosSemidef) (heigen : ∀ i, 0 < hT.1.eigenvalues i) :
    ∃ eigenMax : ℝ, ∃ E : X → ℝ, ∃ H : Matrix X X ℂ, ∃ U : ℝ → Matrix X X ℂ,
      (∃ i, eigenMax = hT.1.eigenvalues i) ∧
      (∀ i, hT.1.eigenvalues i ≤ eigenMax) ∧
      (∀ i, E i = -Real.log (hT.1.eigenvalues i / eigenMax)) ∧
      H = spectralConjugate hT.1.eigenvectorUnitary (fun i => (E i : ℂ)) ∧
      (∀ t, U t = spectralConjugate hT.1.eigenvectorUnitary
        (fun i => Complex.exp (-Complex.I * (t : ℂ) * (E i : ℂ)))) ∧
      H.PosSemidef ∧ (∀ t, (U t)ᴴ * U t = 1) ∧
      (∀ t s, U (t+s) = U t * U s) ∧ U 0 = 1 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ hT.1.eigenvalues Finset.univ_nonempty
  let E (i : X) := -Real.log (hT.1.eigenvalues i / hT.1.eigenvalues k)
  let Q : Matrix X X ℂ := hT.1.eigenvectorUnitary
  let phase (t : ℝ) (i : X) := Complex.exp (-Complex.I * (t : ℂ) * (E i : ℂ))
  have hmax i := hk i (Finset.mem_univ i)
  have hQ : Qᴴ * Q = 1 := unitary.coe_star_mul_self hT.1.eigenvectorUnitary
  have hQ' : Q * Qᴴ = 1 := unitary.coe_mul_star_self hT.1.eigenvectorUnitary
  have hone : spectralConjugate Q 1 = 1 := by
    unfold spectralConjugate
    change Q * diagonal (fun _ => 1) * Qᴴ = 1
    rw [diagonal_one, mul_one, hQ']
  refine ⟨_, E, spectralConjugate Q (fun i => (E i : ℂ)), fun t => spectralConjugate Q (phase t),
    ⟨k, rfl⟩, hmax, fun _ => rfl, rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    have hE : 0 ≤ E i := neg_nonneg.mpr
      (Real.log_nonpos (div_pos (heigen i) (heigen k)).le ((div_le_one (heigen k)).mpr (hmax i)))
    change (0 : ℂ) ≤ (E i : ℂ)
    exact_mod_cast hE
  · intro t
    rw [spectralConjugate_star, spectralConjugate_mul Q hQ, ← hone]
    apply congrArg (spectralConjugate Q)
    funext i
    change star (phase t i) * phase t i = 1
    simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, ← Complex.exp_add]
    rw [show Complex.I * (t : ℂ) * (E i : ℂ) +
      -Complex.I * (t : ℂ) * (E i : ℂ) = 0 by ring, Complex.exp_zero]
  · intro t s
    rw [spectralConjugate_mul Q hQ]
    apply congrArg (spectralConjugate Q)
    funext i
    change phase (t+s) i = phase t i * phase s i
    simp only [phase, Complex.ofReal_add, ← Complex.exp_add]
    congr 1
    ring
  · rw [← hone]
    apply congrArg (spectralConjugate Q)
    funext i
    simp [phase]

end Observer

theorem non_markov_observer_breaks_semigroup :
    ∃ T W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ, T.PosSemidef ∧
      (∀ i, ∑ j, T i j = 1) ∧ W₁.PosSemidef ∧ W₂.PosSemidef ∧
      (hadamard (T^2) W₂).PosSemidef ∧ hadamard (T^2) W₂ ≠ (hadamard T W₁)^2 := by
  let T : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2
  let W : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1
  have hT : T.PosSemidef := by
    apply gram_observer_weight_psd (A := Fin 2) (fun _ _ => 1/2)
    intro i j
    norm_num [T, Fin.sum_univ_two]
  have hW : W.PosSemidef := by
    apply gram_observer_weight_psd (A := Unit) (fun _ _ => 1)
    intro i j
    simp [W]
  use T, W, 1
  refine ⟨hT, by simp [T, Fin.sum_univ_two], hW, PosSemidef.one,
    psd_weight_preserves_reflection_positivity (hT.pow 2) PosSemidef.one, ?_⟩
  intro he
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) he
  norm_num [T, W, hadamard, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h

end
end TongWorld
