import TongWorld.Variational

/-! # Complex reflection positivity and explicit transfer kernels
Finite constructions below prove algebraic/statistical statements. No statement
identifies the analytic continuation with physical time or derives the Born rule. -/
namespace TongWorld
open scoped BigOperators

/-- Complex reflection form with the actual conjugation on the reflected side. -/
noncomputable def reflectionForm {X : Type*} [Fintype X]
    (K : X → X → ℝ) (f : X → ℂ) : ℂ :=
  ∑ x, ∑ y, (K x y : ℂ) * (star (f x) * f y)

/-- The common-boundary factorization is valid for complex observables. -/
theorem complex_conditional_product {X : Type*} [Fintype X]
    (c : X → ℝ) (f : X → ℂ) :
    reflectionForm (fun x y => c x * c y) f =
      star (∑ x, (c x : ℂ) * f x) * (∑ x, (c x : ℂ) * f x) := by
  unfold reflectionForm
  calc
    _ = ∑ x, ∑ y, star ((c x : ℂ) * f x) * ((c y : ℂ) * f y) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      simp

/-- A complex factored likelihood is absorbed by the test function exactly.
For a probabilistic conditioning interpretation the resulting configuration
likelihood must additionally be real nonnegative, with positive normalizer. -/
theorem complex_likelihood_absorption {X : Type*} [Fintype X]
    (K : X → X → ℝ) (a f : X → ℂ) :
    (∑ x, ∑ y, (K x y : ℂ) * (star (a x) * a y) * (star (f x) * f y)) =
      reflectionForm K (fun x => a x * f x) := by
  unfold reflectionForm
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [star_mul]
  ring

/-- Boundary mixtures are real and nonnegative; normalization and positivity of
conditional laws are unnecessary for this stronger Gram-form statement. -/
theorem complex_boundary_reflection_positive {B X : Type*}
    [Fintype B] [Fintype X] (w : B → ℝ) (c : B → X → ℝ) (f : X → ℂ)
    (hw : ∀ b, 0 ≤ w b) :
    (∑ b, (w b : ℂ) * reflectionForm (fun x y => c b x * c b y) f).im = 0 ∧
    0 ≤ (∑ b, (w b : ℂ) * reflectionForm (fun x y => c b x * c b y) f).re := by
  simp_rw [complex_conditional_product]
  have him (z : ℂ) : (star z * z).im = 0 := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hre (z : ℂ) : (star z * z).re = Complex.normSq z := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  constructor
  · rw [Complex.im_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him]
    ring
  · rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro b _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
    exact mul_nonneg (hw b) (Complex.normSq_nonneg _)

/-- The boundary-wise form equals the form of the actual joint mixture kernel. -/
theorem boundary_mixture_form {B X : Type*} [Fintype B] [Fintype X]
    (w : B → ℝ) (c : B → X → ℝ) (f : X → ℂ) :
    reflectionForm (fun x y => ∑ b, w b * (c b x * c b y)) f =
      ∑ b, (w b : ℂ) * reflectionForm (fun x y => c b x * c b y) f := by
  unfold reflectionForm
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ x, ∑ b, ∑ y,
        (w b : ℂ) * ((c b x : ℂ) * (c b y : ℂ)) * (star (f x) * f y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring

theorem joint_reflection_positive {B X : Type*} [Fintype B] [Fintype X]
    (w : B → ℝ) (c : B → X → ℝ) (hw : ∀ b, 0 ≤ w b) (f : X → ℂ) :
    (reflectionForm (fun x y => ∑ b, w b * (c b x * c b y)) f).im = 0 ∧
      0 ≤ (reflectionForm (fun x y => ∑ b, w b * (c b x * c b y)) f).re := by
  rw [boundary_mixture_form]
  exact complex_boundary_reflection_positive w c f hw

/-- Multiplicatively factorized real likelihoods simply change the conditional
amplitudes. Dividing by any positive normalization preserves positivity. -/
theorem factorized_conditioning_positive {B X : Type*}
    [Fintype B] [Fintype X] (w : B → ℝ) (c : B → X → ℝ)
    (a : X → ℝ) (f : X → ℂ) (Z : ℝ)
    (hw : ∀ b, 0 ≤ w b) (hZ : 0 < Z) :
    0 ≤ (∑ b, (w b : ℂ) *
      reflectionForm (fun x y => (c b x * a x) * (c b y * a y)) f).re / Z :=
  div_nonneg (complex_boundary_reflection_positive w (fun b x => c b x * a x)
    f hw).2 hZ.le

/-- Actual normalization of a nonnegative factorized likelihood. -/
noncomputable def factorizedNormalizer {X : Type*} [Fintype X]
    (K : X → X → ℝ) (a : X → ℝ) : ℝ :=
  ∑ x, ∑ y, K x y * a x * a y

noncomputable def conditionedKernel {X : Type*} [Fintype X]
    (K : X → X → ℝ) (a : X → ℝ) (x y : X) : ℝ :=
  K x y * a x * a y / factorizedNormalizer K a

/-- Reweighting and division by the actual normalizer gives a probability law. -/
theorem conditionedKernel_probability {X : Type*} [Fintype X]
    (K : X → X → ℝ) (a : X → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (ha : ∀ x, 0 ≤ a x)
    (hZ : 0 < factorizedNormalizer K a) :
    (∀ x y, 0 ≤ conditionedKernel K a x y) ∧
      ∑ x, ∑ y, conditionedKernel K a x y = 1 := by
  constructor
  · intro x y
    exact div_nonneg (mul_nonneg (mul_nonneg (hK x y) (ha x)) (ha y)) hZ.le
  · unfold conditionedKernel
    simp_rw [← Finset.sum_div]
    exact div_self hZ.ne'

/-- Exact change-of-observable identity for normalized conditioning. -/
theorem conditionedKernel_form {X : Type*} [Fintype X]
    (K : X → X → ℝ) (a : X → ℝ) (f : X → ℂ) :
    reflectionForm (conditionedKernel K a) f =
      ((factorizedNormalizer K a)⁻¹ : ℝ) *
        reflectionForm K (fun x => (a x : ℂ) * f x) := by
  unfold reflectionForm conditionedKernel
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
    star_mul, Complex.star_def, Complex.conj_ofReal, div_eq_mul_inv]
  ring

/-- A reflection-positive probability law remains reflection positive under a
nonnegative real factored likelihood and its positive actual normalizer. -/
theorem conditionedKernel_reflection_positive {X : Type*} [Fintype X]
    (K : X → X → ℝ) (a : X → ℝ)
    (hRP : ∀ f : X → ℂ, (reflectionForm K f).im = 0 ∧
      0 ≤ (reflectionForm K f).re)
    (hZ : 0 < factorizedNormalizer K a) (f : X → ℂ) :
    (reflectionForm (conditionedKernel K a) f).im = 0 ∧
      0 ≤ (reflectionForm (conditionedKernel K a) f).re := by
  rw [conditionedKernel_form]
  have h := hRP (fun x => (a x : ℂ) * f x)
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  constructor
  · rw [h.1, mul_zero]
  · exact mul_nonneg (inv_nonneg.mpr hZ.le) h.2

noncomputable def fairSign (x : Bool) : ℂ := if x then 1 else -1
noncomputable def oppositeJoint (x y : Bool) : ℝ := if x = y then 0 else 1 / 2

/-- Conditioning independent fair signs to be opposite is a legitimate law. -/
theorem oppositeJoint_is_probability :
    (∀ x y, 0 ≤ oppositeJoint x y) ∧ ∑ x : Bool, ∑ y : Bool, oppositeJoint x y = 1 := by
  constructor
  · intro x y
    unfold oppositeJoint
    split_ifs <;> norm_num
  · norm_num [oppositeJoint, Fintype.sum_bool]

/-- The unconditioned iid law is reflection positive for every complex test. -/
theorem independent_fair_reflection_positive (f : Bool → ℂ) :
    0 ≤ (reflectionForm (fun _ _ => (1 / 4 : ℝ)) f).re := by
  have h := (complex_boundary_reflection_positive
    (B := Unit) (fun _ => (1 : ℝ)) (fun _ (_ : Bool) => (1 / 2 : ℝ)) f
    (by intro _; norm_num)).2
  norm_num at h
  exact h

/-- Its opposite-sign event has positive probability, so conditioning is defined. -/
theorem opposite_event_probability :
    (∑ x : Bool, ∑ y : Bool, if x ≠ y then (1 / 4 : ℝ) else 0) = 1 / 2 := by
  norm_num [Fintype.sum_bool]

/-- Exact negative value, not a numerical candidate counterexample. -/
theorem arbitrary_conditioning_breaks_reflection_positivity :
    reflectionForm oppositeJoint fairSign = -1 := by
  norm_num [reflectionForm, oppositeJoint, fairSign, Fintype.sum_bool]

/-- Spectral interpolation between the constant and alternating modes. -/
noncomputable def twoStateKernel (r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + r) / 2, (1 - r) / 2; (1 - r) / 2, (1 + r) / 2]

theorem twoStateKernel_mul (r s : ℂ) :
    twoStateKernel r * twoStateKernel s = twoStateKernel (r * s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoStateKernel, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem twoStateKernel_one : twoStateKernel 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [twoStateKernel]

theorem twoStateKernel_modes (r : ℂ) :
    (twoStateKernel r).mulVec ![1, 1] = ![1, 1] ∧
    (twoStateKernel r).mulVec ![1, -1] = r • ![1, -1] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [twoStateKernel, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The spectral quadratic form is a sum of two squared complex mode norms. -/
theorem twoStateKernel_quadratic (r : ℝ) (z : Fin 2 → ℂ) :
    (∑ i, star (z i) * ((twoStateKernel (r : ℂ)).mulVec z) i).re =
      Complex.normSq (z 0 + z 1) / 2 + r * Complex.normSq (z 0 - z 1) / 2 := by
  simp [twoStateKernel, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.star_def, Complex.normSq_apply]
  ring

/-- Positivity of the actual matrix form, not merely nonnegative entries. -/
theorem twoStateKernel_positive (r : ℝ) (hr : 0 ≤ r) (z : Fin 2 → ℂ) :
    0 ≤ (∑ i, star (z i) * ((twoStateKernel (r : ℂ)).mulVec z) i).re := by
  rw [twoStateKernel_quadratic]
  exact add_nonneg (div_nonneg (Complex.normSq_nonneg _) (by norm_num))
    (div_nonneg (mul_nonneg hr (Complex.normSq_nonneg _)) (by norm_num))

/-- Iterating the static transfer kernel multiplies its nontrivial eigenvalue. -/
theorem twoStateKernel_pow (r : ℂ) (n : ℕ) :
    twoStateKernel r ^ n = twoStateKernel (r ^ n) := by
  induction n with
  | zero => simp [twoStateKernel_one]
  | succ n ih => rw [pow_succ, ih, twoStateKernel_mul, pow_succ]

noncomputable def twoStateMarkov (ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twoStateKernel (Real.exp (-ω * t) : ℂ)

/-- Exact positive-time semigroup composition, with its analytic extension to all
real parameters; stochastic positivity below requires ω,t ≥ 0. -/
theorem twoStateMarkov_semigroup (ω s t : ℝ) :
    twoStateMarkov ω s * twoStateMarkov ω t = twoStateMarkov ω (s + t) := by
  unfold twoStateMarkov
  rw [twoStateKernel_mul]
  rw [mul_add, Real.exp_add, Complex.ofReal_mul]

theorem twoStateMarkov_stochastic (ω t : ℝ) (hω : 0 ≤ ω) (ht : 0 ≤ t) :
    (∀ i j, 0 ≤ (twoStateMarkov ω t i j).re) ∧
    (∀ i, ∑ j, twoStateMarkov ω t i j = 1) := by
  have hr0 := (Real.exp_pos (-ω * t)).le
  have hr1 : Real.exp (-ω * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  simp only [neg_mul] at hr0 hr1
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [twoStateMarkov, twoStateKernel, Complex.div_re, -Complex.ofReal_exp] <;> linarith
  · intro i
    fin_cases i <;> simp [twoStateMarkov, twoStateKernel, Fin.sum_univ_two] <;> ring

/-- The unitary continuation written directly in trigonometric coordinates. -/
noncomputable def twoStateUnitary (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twoStateKernel ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))

theorem twoStateUnitary_unitary (θ : ℝ) :
    (twoStateUnitary θ).conjTranspose * twoStateUnitary θ = 1 := by
  have hc : (twoStateUnitary θ).conjTranspose =
      twoStateKernel ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoStateUnitary, twoStateKernel, Matrix.conjTranspose_apply,
        map_div₀, map_add, map_sub, map_mul, Complex.star_def,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [hc]
  unfold twoStateUnitary
  rw [twoStateKernel_mul]
  have hphase : ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) *
      ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) = 1 := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hphase, twoStateKernel_one]

/-- The oscillatory extension forms a group on all real parameters. -/
theorem twoStateUnitary_group (s t : ℝ) :
    twoStateUnitary s * twoStateUnitary t = twoStateUnitary (s + t) := by
  unfold twoStateUnitary
  rw [twoStateKernel_mul]
  apply congrArg twoStateKernel
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Real.cos_add, Real.sin_add,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The Born return probability is oscillatory, unlike the Markov diagonal. -/
theorem twoStateUnitary_return_probability (θ : ℝ) :
    Complex.normSq (twoStateUnitary θ 0 0) = (Real.cos (θ / 2)) ^ 2 := by
  simp [twoStateUnitary, twoStateKernel, Complex.normSq_apply,
    Complex.div_re, Complex.div_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hdouble := Real.cos_two_mul (θ / 2)
  have hangle : 2 * (θ / 2) = θ := by ring
  rw [hangle] at hdouble
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]

/-- Eigenvalue distribution of the equally weighted binary signal ensemble. -/
noncomputable def binarySignalSpectrum (p : ℝ) (b : Bool) : ℝ :=
  if b then 1 / 2 + Real.sqrt (p * (1 - p)) else 1 / 2 - Real.sqrt (p * (1 - p))

/-- The explicit density matrix whose spectrum is used by the entropy bound. -/
noncomputable def binarySignalDensity (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, (Real.sqrt (p * (1 - p)) : ℂ);
    (Real.sqrt (p * (1 - p)) : ℂ), 1 / 2]

/-- The explicit density matrix is exactly the equal mixture of the two
normalized real-amplitude signal projectors (with complex conjugation). -/
theorem binarySignalDensity_eq_ensemble (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    binarySignalDensity p = fun i j =>
      ((![((Real.sqrt p : ℝ) : ℂ), (Real.sqrt (1 - p) : ℂ)] i) *
          star (![ (Real.sqrt p : ℂ), (Real.sqrt (1 - p) : ℂ)] j) +
        (![ (Real.sqrt (1 - p) : ℂ), (Real.sqrt p : ℂ)] i) *
          star (![ (Real.sqrt (1 - p) : ℂ), (Real.sqrt p : ℂ)] j)) / 2 := by
  have h0 := Real.sq_sqrt hp
  have h1 := Real.sq_sqrt (sub_nonneg.mpr hp1)
  have hm := Real.sqrt_mul hp (1 - p)
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [binarySignalDensity, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.star_def] <;> nlinarith

/-- Both eigenvalues are certified against actual matrix-vector products. -/
theorem binarySignalDensity_spectrum (p : ℝ) :
    (binarySignalDensity p).mulVec ![1, 1] =
      (binarySignalSpectrum p true : ℂ) • ![1, 1] ∧
    (binarySignalDensity p).mulVec ![1, -1] =
      (binarySignalSpectrum p false : ℂ) • ![1, -1] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [binarySignalDensity, binarySignalSpectrum, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] <;> ring

theorem binarySignalSpectrum_probability (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ b, 0 ≤ binarySignalSpectrum p b) ∧ ∑ b, binarySignalSpectrum p b = 1 := by
  have hs0 := Real.sqrt_nonneg (p * (1 - p))
  have hs2 := Real.sq_sqrt (mul_nonneg hp (sub_nonneg.mpr hp1))
  have hs1 : Real.sqrt (p * (1 - p)) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (p - 1 / 2)]
  constructor
  · intro b
    cases b <;> simp [binarySignalSpectrum] <;> linarith
  · simp [binarySignalSpectrum, Fintype.sum_bool]
    norm_num

/-- Strict saving in ensemble entropy for every interior binary transition
parameter. At p = 1/2 the classical model also merges to one state, so this is
not asserted to be a strict operational advantage there. -/
theorem binarySignal_entropy_lt_one_bit (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    finiteEntropy (binarySignalSpectrum p) < Real.log 2 := by
  have hprob := binarySignalSpectrum_probability p hp.le hp1.le
  have hw : ∀ _ : Bool, 0 < (1 : ℝ) := by intro _; norm_num
  have hne : binarySignalSpectrum p ≠ gibbsLaw (fun _ : Bool => (1 : ℝ)) := by
    intro h
    have ht := congrFun h true
    have hs := Real.sqrt_pos.2 (mul_pos hp (sub_pos.mpr hp1))
    simp [binarySignalSpectrum, gibbsLaw, finitePartition, Fintype.sum_bool] at ht
    linarith
  have h := finiteKL_pos_of_ne (binarySignalSpectrum p)
    (gibbsLaw (fun _ : Bool => (1 : ℝ))) hprob.1 (gibbsLaw_pos _ hw)
    hprob.2 (gibbsLaw_sum _ hw) hne
  rw [entropy_uniform_gap _ hprob.2] at h
  norm_num at h
  linarith

end TongWorld
