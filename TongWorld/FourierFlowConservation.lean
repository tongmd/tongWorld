import TongWorld.ConfigurationLawSelection
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Continuous Fourier expansion and integer flow conservation -/

namespace TongWorld

open MeasureTheory Set
open scoped BigOperators

noncomputable section

abbrev μ_prod := circleProduct

def localKernel (j : ℕ) (b θ φ : ℝ) : ℝ :=
  (1 + b * Real.cos ((j : ℝ) * (θ - φ))) / 2

def heteroPartition (n : ℕ) {A : Type*} [Fintype A]
    (E : A → Fin n × Fin n) (j : A → ℕ) (b : A → ℝ) : ℝ :=
  ∫ θ, ∏ e, localKernel (j e) (b e) (θ (E e).1) (θ (E e).2) ∂μ_prod n

def charge (s : Fin 3) : ℤ := (s.val : ℤ) - 1

def FourierFlow.modeWeight (b : ℝ) (s : ℤ) : ℝ :=
  if s = 0 then 1 else if s = 1 ∨ s = -1 then b / 2 else 0

abbrev validSignAssignments (m : ℕ) : Finset (Fin m → Fin 3) := Finset.univ

def flowDiv {n : ℕ} {A : Type*} [Fintype A]
    (E : A → Fin n × Fin n) (j : A → ℕ) (s : A → Fin 3) (v : Fin n) : ℤ :=
  (∑ e, if (E e).1 = v then charge (s e) * (j e : ℤ) else 0) -
  ∑ e, if (E e).2 = v then charge (s e) * (j e : ℤ) else 0

private def angularChar (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem angularChar_add (x y : ℝ) : angularChar (x + y) = angularChar x * angularChar y := by
  simp [angularChar, add_mul, Complex.exp_add]

private theorem angularChar_sum {A : Type*} (S : Finset A) (f : A → ℝ) :
    angularChar (∑ a ∈ S, f a) = ∏ a ∈ S, angularChar (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [angularChar]
  | insert a S ha ih => simp [ha, angularChar_add, ih]

private theorem angularChar_norm (x : ℝ) : ‖angularChar x‖ = 1 := by
  simp [angularChar, Complex.norm_exp, Complex.mul_re]

private theorem angularChar_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun x => angularChar (f x)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp hf).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => (angularChar_norm (f x)).le

private theorem circle_character_integral (k : ℤ) :
    ∫ x, angularChar ((k : ℝ) * x) ∂μ_circle = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [angularChar]
  simp only [hk, if_false]
  have hi : Integrable (fun x : ℝ => angularChar ((k : ℝ) * x)) μ_circle :=
    angularChar_integrable (by fun_prop)
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hs (x : ℝ) : Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    simp [zsmul_eq_mul, Real.sin_periodic.zsmul k]
  have hc (x : ℝ) : Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
    simp [zsmul_eq_mul, Real.cos_periodic.zsmul k]
  apply Complex.ext
  · change RCLike.re (∫ x, angularChar ((k : ℝ) * x) ∂μ_circle) = _
    rw [← integral_re hi]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, angularChar, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re]
    rw [circle_integral_eq_interval, intervalIntegral.integral_comp_mul_left _ hn]
    have hh : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by simpa using hs 0
    simp [integral_cos, hh]
  · change RCLike.im (∫ x, angularChar ((k : ℝ) * x) ∂μ_circle) = _
    rw [← integral_im hi]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, angularChar, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, zero_mul, mul_one, add_zero, zero_add, Complex.zero_im]
    rw [circle_integral_eq_interval, intervalIntegral.integral_comp_mul_left _ hn]
    have hh := hc 0
    simp [integral_sin, hh]

private theorem kernel_expansion (j : ℕ) (b θ φ : ℝ) :
    (2 : ℂ) * (localKernel j b θ φ : ℂ) =
      ∑ a : Fin 3, (FourierFlow.modeWeight b (charge a) : ℂ) *
        angularChar ((charge a : ℝ) * (j : ℝ) * (θ - φ)) := by
  rw [Fin.sum_univ_three]
  simp only [charge, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_sub, sub_self, show (2 : ℤ) - 1 = 1 by decide]
  simp only [FourierFlow.modeWeight, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide,
    one_ne_zero, if_false, if_true, or_true, true_or, Int.cast_neg, Int.cast_one,
    Int.cast_zero, zero_mul, mul_zero, one_mul, neg_one_mul, neg_mul]
  simp only [localKernel, angularChar, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_zero]
  simp [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_mul]
  push_cast
  ring

private theorem phase_by_vertex {n : ℕ} {A : Type*} [Fintype A]
    (E : A → Fin n × Fin n) (j : A → ℕ) (s : A → Fin 3) (θ : Fin n → ℝ) :
    (∑ e, (charge (s e) : ℝ) * (j e : ℝ) * (θ (E e).1 - θ (E e).2)) =
      ∑ v, (flowDiv E j s v : ℝ) * θ v := by
  simp only [flowDiv, Int.cast_sub, Int.cast_sum, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Int.cast_ite, Int.cast_mul, Int.cast_natCast, Int.cast_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_sub, Finset.sum_sub_distrib]

private theorem product_character_integral {n : ℕ} (k : Fin n → ℤ) :
    (∫ θ, angularChar (∑ v, (k v : ℝ) * θ v) ∂μ_prod n) =
      if ∀ v, k v = 0 then 1 else 0 := by
  classical
  letI : MeasureSpace ℝ := ⟨μ_circle⟩
  rw [show (fun θ : Fin n → ℝ => angularChar (∑ v, (k v : ℝ) * θ v)) =
    (fun θ => ∏ v, angularChar ((k v : ℝ) * θ v)) from funext fun θ => angularChar_sum _ _]
  change (∫ θ : Fin n → ℝ, ∏ v, angularChar ((k v : ℝ) * θ v)) = _
  letI : IsProbabilityMeasure (volume : Measure ℝ) := inferInstanceAs (IsProbabilityMeasure μ_circle)
  rw [integral_fintype_prod_eq_prod (Fin n) (fun v x => angularChar ((k v : ℝ) * x))]
  change (∏ v, ∫ x, angularChar ((k v : ℝ) * x) ∂μ_circle) = _
  simp_rw [circle_character_integral]
  split_ifs with h
  · simp [h]
  · push_neg at h
    obtain ⟨v, hv⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

theorem fourier_flow_conservation_theorem {n : ℕ} {A : Type*} [Fintype A]
    [DecidableEq A] (E : A → Fin n × Fin n) (j : A → ℕ) (b : A → ℝ) :
    2 ^ Fintype.card A * heteroPartition n E j b =
      ∑ s : A → Fin 3, if ∀ v, flowDiv E j s v = 0 then
        ∏ e, FourierFlow.modeWeight (b e) (charge (s e)) else 0 := by
  classical
  have hexpand (θ : Fin n → ℝ) :
      (2 : ℂ) ^ Fintype.card A * (∏ e, (localKernel (j e) (b e)
        (θ (E e).1) (θ (E e).2) : ℂ)) =
      ∑ s : A → Fin 3, (∏ e, (FourierFlow.modeWeight (b e) (charge (s e)) : ℂ)) *
        angularChar (∑ v, (flowDiv E j s v : ℝ) * θ v) := by
    rw [← Finset.card_univ (α := A), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp_rw [kernel_expansion, Fintype.prod_sum, Finset.prod_mul_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← angularChar_sum, phase_by_vertex]
  have hi (s : A → Fin 3) : Integrable
      (fun θ : Fin n → ℝ => (∏ e, (FourierFlow.modeWeight (b e) (charge (s e)) : ℂ)) *
        angularChar (∑ v, (flowDiv E j s v : ℝ) * θ v)) (μ_prod n) := by
    apply Integrable.const_mul
    exact angularChar_integrable (by fun_prop)
  apply Complex.ofReal_injective
  simp only [heteroPartition, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    ← integral_complex_ofReal, Complex.ofReal_prod, Complex.ofReal_sum, ← integral_const_mul]
  simp_rw [hexpand]
  rw [integral_finset_sum _ (fun s _ => hi s)]
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_const_mul, product_character_integral]
  by_cases h : ∀ v, flowDiv E j s v = 0 <;> simp [h]

theorem fourier_flow_orientation_invariant {n : ℕ} {A : Type*} [Fintype A]
    (E : A → Fin n × Fin n) (j : A → ℕ) (b : A → ℝ) (reverse : A → Bool) :
    heteroPartition n (fun e => if reverse e then (E e).swap else E e) j b =
      heteroPartition n E j b := by
  unfold heteroPartition
  congr 1
  funext θ
  apply Finset.prod_congr rfl
  intro e _
  dsimp only
  split_ifs
  · simp only [Prod.fst_swap, Prod.snd_swap, localKernel]
    rw [show (j e : ℝ) * (θ (E e).2 - θ (E e).1) =
      -((j e : ℝ) * (θ (E e).1 - θ (E e).2)) by ring, Real.cos_neg]
  · rfl

private theorem charge_injective : Function.Injective charge := by
  intro a b h
  apply Fin.ext
  unfold charge at h
  omega

private theorem charge_cases (a : Fin 3) : charge a = -1 ∨ charge a = 0 ∨ charge a = 1 := by
  fin_cases a <;> decide

private theorem zero_assignment_weight {A : Type*} [Fintype A] (b : A → ℝ) :
    ∏ e, FourierFlow.modeWeight (b e) (charge ((fun _ : A => (1 : Fin 3)) e)) = 1 := by
  have h : charge 1 = 0 := by decide
  simp [FourierFlow.modeWeight, h]

private theorem sum_divergence {n : ℕ} {A : Type*} [Fintype A]
    (E : A → Fin n × Fin n) (j : A → ℕ) (s : A → Fin 3) : ∑ v, flowDiv E j s v = 0 := by
  unfold flowDiv
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  simp

/-- A forest can be specified by requiring a cut crossed by each edge alone. -/
def EveryEdgeBridge {n : ℕ} {A : Type*} (E : A → Fin n × Fin n) : Prop :=
  ∀ e, ∃ S : Finset (Fin n), (E e).1 ∈ S ∧ (E e).2 ∉ S ∧
    ∀ a, a ≠ e → ((E a).1 ∈ S ↔ (E a).2 ∈ S)

theorem hetero_tree_law_neutral {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (E : A → Fin n × Fin n) (j : A → ℕ) (b : A → ℝ)
    (hj : ∀ e, 0 < j e) (hforest : EveryEdgeBridge E) :
    heteroPartition n E j b = (1/2) ^ Fintype.card A := by
  classical
  have hzero (s : A → Fin 3) (hs : ∀ v, flowDiv E j s v = 0) : s = fun _ => 1 := by
    funext e
    obtain ⟨S, hsrc, htgt, hcut⟩ := hforest e
    have hz : ∑ v ∈ S, flowDiv E j s v = 0 := by simp [hs]
    unfold flowDiv at hz
    rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := S),
      ← Finset.sum_sub_distrib] at hz
    simp only [Finset.sum_ite_eq] at hz
    have hsum : (∑ a, ((if (E a).1 ∈ S then charge (s a) * (j a : ℤ) else 0) -
        (if (E a).2 ∈ S then charge (s a) * (j a : ℤ) else 0))) =
        charge (s e) * (j e : ℤ) := by
      rw [Finset.sum_eq_single e]
      · simp [hsrc, htgt]
      · intro a _ ha
        by_cases hm : (E a).1 ∈ S
        · simp [hm, (hcut a ha).mp hm]
        · have hm' : (E a).2 ∉ S := fun hz => hm ((hcut a ha).mpr hz)
          simp [hm, hm']
      · simp
    rw [hsum] at hz
    apply charge_injective
    have hj' : (j e : ℤ) ≠ 0 := by exact_mod_cast (hj e).ne'
    have hs₀ := (mul_eq_zero.mp hz).resolve_right hj'
    simpa [show charge 1 = 0 by decide] using hs₀
  have h := fourier_flow_conservation_theorem E j b
  rw [Finset.sum_eq_single (fun _ : A => (1 : Fin 3))] at h
  · have hz : ∀ v, flowDiv E j (fun _ => 1) v = 0 := by
      simp [flowDiv, show charge 1 = 0 by decide]
    rw [if_pos hz, zero_assignment_weight] at h
    rw [div_pow, one_pow]
    exact (eq_div_iff (by positivity)).mpr (by simpa only [mul_comm] using h)
  · intro s _ hs
    simp [show ¬ ∀ v, flowDiv E j s v = 0 from fun hz => hs (hzero s hz)]
  · simp

def cycleEdges (n : ℕ) (e : Fin n) : Fin n × Fin n := (e, finRotate n e)

private theorem cycle_flow_const {n : ℕ} (j : Fin n → ℕ) (s : Fin n → Fin 3)
    (h : ∀ v, flowDiv (cycleEdges n) j s v = 0) :
    ∀ i k, charge (s i) * (j i : ℤ) = charge (s k) * (j k : ℤ) := by
  let f := fun e => charge (s e) * (j e : ℤ)
  have hstep (e : Fin n) : f (finRotate n e) = f e := by
    specialize h (finRotate n e)
    simpa [flowDiv, cycleEdges, f, Finset.sum_ite_eq, sub_eq_zero] using h
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    have hall (i : Fin (n+1)) : f i = f 0 := by
      obtain ⟨k, hk⟩ := i
      induction k with
      | zero => rfl
      | succ k ih =>
        have hnext := hstep ⟨k, by omega⟩
        rw [finRotate_of_lt (show k < n by omega)] at hnext
        exact hnext.trans (ih (by omega))
    exact fun i k => (hall i).trans (hall k).symm

private theorem cycle_const_flow {n : ℕ} (s : Fin n → Fin 3) (j : Fin n → ℕ)
    (h : ∀ i k, charge (s i) * (j i : ℤ) = charge (s k) * (j k : ℤ)) :
    ∀ v, flowDiv (cycleEdges n) j s v = 0 := by
  intro v
  have he (e : Fin n) : finRotate n e = v ↔ e = (finRotate n).symm v :=
    (finRotate n).apply_eq_iff_eq_symm_apply
  simp only [flowDiv, cycleEdges, he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact sub_eq_zero.mpr (h v _)

private theorem cycle_balanced_iff {n : ℕ} (hn : 0 < n) (j : Fin n → ℕ) (s : Fin n → Fin 3)
    (hj : ∀ e, 0 < j e) :
    (∀ v, flowDiv (cycleEdges n) j s v = 0) ↔
    s = (fun _ => 1) ∨ ((∀ i k, j i = j k) ∧ (s = (fun _ => 0) ∨ s = (fun _ => 2))) := by
  let e₀ : Fin n := ⟨0,hn⟩
  have hp (i : Fin n) : 0 < (j i : ℤ) := by exact_mod_cast hj i
  have hh (a b : Fin 3) (i k : Fin n)
      (he : charge a * (j i : ℤ) = charge b * (j k : ℤ)) : a = b := by
    rcases charge_cases a with ha | ha | ha <;> rcases charge_cases b with hb | hb | hb <;>
      rw [ha,hb] at he <;> simp at he <;>
      first | exact charge_injective (ha.trans hb.symm) | linarith [hp i, hp k]
  constructor
  · intro hb
    have h := cycle_flow_const j s hb
    have hs : s = fun _ => s e₀ := funext fun i => hh _ _ i e₀ (h i e₀)
    have hs₀ : charge (s e₀) = 0 → s = fun _ => 1 := fun h₀ =>
      hs.trans (congrArg (fun a => fun _ => a) (charge_injective (h₀.trans (by decide))))
    rcases charge_cases (s e₀) with h₀ | h₀ | h₀
    · right
      have h₁ : s = fun _ => 0 :=
        hs.trans (congrArg (fun a => fun _ => a) (charge_injective (h₀.trans (by decide))))
      refine ⟨fun i k => ?_, Or.inl h₁⟩
      simpa [h₁, show charge 0 = -1 by decide] using h i k
    · exact Or.inl (hs₀ h₀)
    · right
      have h₁ : s = fun _ => 2 :=
        hs.trans (congrArg (fun a => fun _ => a) (charge_injective (h₀.trans (by decide))))
      refine ⟨fun i k => ?_, Or.inr h₁⟩
      simpa [h₁, show charge 2 = 1 by decide] using h i k
  · rintro (rfl | ⟨h, rfl | rfl⟩) <;>
      apply cycle_const_flow <;> intro i k
    · simp [show charge 1 = 0 by decide]
    · rw [h i k]
    · rw [h i k]

theorem hetero_cycle_law_agreement {n : ℕ} (hn : 2 ≤ n)
    (j : Fin n → ℕ) (b : Fin n → ℝ) (hj : ∀ e, 0 < j e) :
    heteroPartition n (cycleEdges n) j b = (1/2)^n *
      (1 + if ∀ i k, j i = j k then 2 * ∏ e, b e / 2 else 0) := by
  classical
  have h := fourier_flow_conservation_theorem (cycleEdges n) j b
  rw [Fintype.card_fin] at h
  have hn' : 0 < n := by omega
  let e₀ : Fin n := ⟨0,hn'⟩
  have hne (c d : Fin 3) (hcd : c ≠ d) :
      (fun _ : Fin n => c) ≠ fun _ => d := fun he => hcd (congrFun he e₀)
  have he (s : Fin n → Fin 3) :
      (if ∀ v, flowDiv (cycleEdges n) j s v = 0 then
        ∏ e, FourierFlow.modeWeight (b e) (charge (s e)) else 0) =
      (if s = (fun _ => 1) then 1 else 0) +
        if ∀ i k, j i = j k then
          (if s = (fun _ => 0) then ∏ e, b e/2 else 0) +
          (if s = (fun _ => 2) then ∏ e, b e/2 else 0)
        else 0 := by
    rw [if_congr (cycle_balanced_iff hn' j s hj) rfl rfl]
    by_cases h₁ : s = fun _ => 1
    · subst s
      simp [hne, zero_assignment_weight]
    by_cases h₀ : s = fun _ => 0
    · subst s
      by_cases hj' : ∀ i k, j i = j k <;>
        simp [h₁, hj', hne, FourierFlow.modeWeight, show charge 0 = -1 by decide]
    by_cases h₂ : s = fun _ => 2
    · subst s
      by_cases hj' : ∀ i k, j i = j k <;>
        simp [h₁, h₀, hj', FourierFlow.modeWeight, show charge 2 = 1 by decide]
    · simp [h₁, h₀, h₂]
  simp_rw [he] at h
  have hsum : (∑ s : Fin n → Fin 3, ((if s = (fun _ => 1) then (1 : ℝ) else 0) +
      if ∀ i k, j i = j k then
          (if s = (fun _ => 0) then ∏ e, b e/2 else 0) +
          (if s = (fun _ => 2) then ∏ e, b e/2 else 0)
        else 0)) = 1 + if ∀ i k, j i = j k then 2 * ∏ e, b e/2 else 0 := by
      by_cases hj' : ∀ i k, j i = j k <;>
        simp [hj', Finset.sum_add_distrib, Finset.sum_ite_eq', two_mul]
  rw [hsum] at h
  apply (mul_left_cancel₀ (by positivity : (2 : ℝ)^n ≠ 0))
  rw [h, ← mul_assoc, ← mul_pow]
  norm_num

def parallelEdges {m : ℕ} (_ : Fin m) : Fin 2 × Fin 2 := (0,1)

theorem parallel_fourier_partition {m : ℕ} (j : Fin m → ℕ) (b : Fin m → ℝ) :
    2^m * heteroPartition 2 parallelEdges j b =
      ∑ s : Fin m → Fin 3, if ∑ e, charge (s e) * (j e : ℤ) = 0 then
        ∏ e, FourierFlow.modeWeight (b e) (charge (s e)) else 0 := by
  have h := fourier_flow_conservation_theorem parallelEdges j b
  rw [Fintype.card_fin] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro s _
  have he : (∀ v, flowDiv parallelEdges j s v = 0) ↔
      ∑ e, charge (s e) * (j e : ℤ) = 0 := by
    constructor
    · intro hh
      simpa [flowDiv, parallelEdges] using hh 0
    · intro hh v
      fin_cases v <;> simp [flowDiv, parallelEdges, hh]
  rw [if_congr he rfl rfl]

theorem sum_fin_functions_succ {m : ℕ} {D R : Type*} [Fintype D] [DecidableEq D]
    [AddCommMonoid R] (f : (Fin (m+1) → D) → R) :
    ∑ s, f s = ∑ a : D, ∑ s : Fin m → D, f (Fin.cons a s) := by
  rw [← Fintype.sum_prod_type (f := fun x : D × (Fin m → D) => f (Fin.cons x.1 x.2))]
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => D)).symm _ _
    (by intro x; simp)

set_option maxHeartbeats 1500000 in
theorem theta_graph_integer_resonance_and_dominance {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    let Z := fun j : Fin 3 → ℕ => heteroPartition 2 parallelEdges j (fun _ => b)
    2^3 * Z ![1,1,1] = 1 + (3/2)*b^2 ∧
    2^3 * Z ![1,1,2] = 1 + (1/2)*b^2 + (1/4)*b^3 ∧
    2^3 * Z ![1,2,3] = 1 + (1/4)*b^3 ∧
    2^3 * Z ![1,2,4] = 1 ∧
    Z ![1,2,4] < Z ![1,2,3] ∧ Z ![1,1,2] < Z ![1,1,1] := by
  dsimp only
  have Z111 : 2^3 * heteroPartition 2 parallelEdges ![1,1,1] (fun _ => b) =
      1 + (3/2)*b^2 := by
    have hlast : (![1,1,1] : Fin 3 → ℕ) 2 = 1 := rfl
    rw [parallel_fourier_partition]
    simp only [sum_fin_functions_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ]
    norm_num [charge, FourierFlow.modeWeight, Fin.val_succ, hlast]
    <;> ring
  have Z112 : 2^3 * heteroPartition 2 parallelEdges ![1,1,2] (fun _ => b) =
      1 + (1/2)*b^2 + (1/4)*b^3 := by
    have hlast : (![1,1,2] : Fin 3 → ℕ) 2 = 2 := rfl
    rw [parallel_fourier_partition]
    simp only [sum_fin_functions_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ]
    norm_num [charge, FourierFlow.modeWeight, Fin.val_succ, hlast]
    <;> ring
  have Z123 : 2^3 * heteroPartition 2 parallelEdges ![1,2,3] (fun _ => b) =
      1 + (1/4)*b^3 := by
    have hlast : (![1,2,3] : Fin 3 → ℕ) 2 = 3 := rfl
    rw [parallel_fourier_partition]
    simp only [sum_fin_functions_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ]
    norm_num [charge, FourierFlow.modeWeight, Fin.val_succ, hlast]
    <;> ring
  have Z124 : 2^3 * heteroPartition 2 parallelEdges ![1,2,4] (fun _ => b) = 1 := by
    have hlast : (![1,2,4] : Fin 3 → ℕ) 2 = 4 := rfl
    rw [parallel_fourier_partition]
    simp only [sum_fin_functions_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ]
    norm_num [charge, FourierFlow.modeWeight, Fin.val_succ, hlast]
  refine ⟨Z111, Z112, Z123, Z124, ?_, ?_⟩
  · linarith only [Z123, Z124, pow_pos hb 3]
  · nlinarith only [Z111, Z112, sq_pos_of_pos hb, mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg b)]

/-- Transport endpoints along an injection of the vertex sets. -/
def embedEdges {n N : ℕ} {A : Type*} (ι : Fin n ↪ Fin N) (E : A → Fin n × Fin n) :
    A → Fin N × Fin N := fun e => (ι (E e).1, ι (E e).2)

private theorem embedded_div_at {n N : ℕ} {A : Type*} [Fintype A]
    (ι : Fin n ↪ Fin N) (E : A → Fin n × Fin n) (j : A → ℕ) (s : A → Fin 3)
    (v : Fin n) : flowDiv (embedEdges ι E) j s (ι v) = flowDiv E j s v := by
  simp [flowDiv, embedEdges, ι.injective.eq_iff]

private theorem embedded_div_outside {n N : ℕ} {A : Type*} [Fintype A]
    (ι : Fin n ↪ Fin N) (E : A → Fin n × Fin n) (j : A → ℕ) (s : A → Fin 3)
    (v : Fin N) (hv : ∀ a, ι a ≠ v) : flowDiv (embedEdges ι E) j s v = 0 := by
  simp [flowDiv, embedEdges, hv]

private theorem embedded_balanced {n N : ℕ} {A : Type*} [Fintype A]
    (ι : Fin n ↪ Fin N) (E : A → Fin n × Fin n) (j : A → ℕ) (s : A → Fin 3) :
    (∀ v, flowDiv (embedEdges ι E) j s v = 0) ↔ ∀ v, flowDiv E j s v = 0 := by
  constructor
  · intro h v
    rw [← embedded_div_at ι E j s v]
    exact h _
  · intro h v
    by_cases hv : ∃ a, ι a = v
    · obtain ⟨a,rfl⟩ := hv
      rw [embedded_div_at]
      exact h a
    · exact embedded_div_outside ι E j s v (not_exists.mp hv)

private theorem vanishes_from_one_exception {N : ℕ} (f : Fin N → ℤ) (v₀ : Fin N)
    (hs : ∑ v, f v = 0) (h : ∀ v, v ≠ v₀ → f v = 0) :
    ∀ v, f v = 0 := by
  intro v
  by_cases hv : v = v₀
  · subst v
    rwa [Finset.sum_eq_single v₀ (fun w _ hw => h w hw) (by simp)] at hs
  · exact h v hv

theorem articulation_vertex_decoupling {n₁ n₂ N : ℕ} {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ι₁ : Fin n₁ ↪ Fin N) (ι₂ : Fin n₂ ↪ Fin N) (v₀ : Fin N)
    (hinter : ∀ a b, ι₁ a = ι₂ b → ι₁ a = v₀)
    (E₁ : A → Fin n₁ × Fin n₁) (E₂ : B → Fin n₂ × Fin n₂)
    (j₁ : A → ℕ) (j₂ : B → ℕ) (b₁ : A → ℝ) (b₂ : B → ℝ) :
    heteroPartition N (Sum.elim (embedEdges ι₁ E₁) (embedEdges ι₂ E₂))
      (Sum.elim j₁ j₂) (Sum.elim b₁ b₂) =
      heteroPartition n₁ E₁ j₁ b₁ * heteroPartition n₂ E₂ j₂ b₂ := by
  classical
  let E := Sum.elim (embedEdges ι₁ E₁) (embedEdges ι₂ E₂)
  let j := Sum.elim j₁ j₂
  let b := Sum.elim b₁ b₂
  let W := fun s : A ⊕ B → Fin 3 => if ∀ v, flowDiv E j s v = 0 then
    ∏ e, FourierFlow.modeWeight (b e) (charge (s e)) else 0
  let W₁ := fun s : A → Fin 3 => if ∀ v, flowDiv E₁ j₁ s v = 0 then
    ∏ e, FourierFlow.modeWeight (b₁ e) (charge (s e)) else 0
  let W₂ := fun s : B → Fin 3 => if ∀ v, flowDiv E₂ j₂ s v = 0 then
    ∏ e, FourierFlow.modeWeight (b₂ e) (charge (s e)) else 0
  let equiv := Equiv.sumArrowEquivProdArrow A B (Fin 3)
  have hfactor (s : A ⊕ B → Fin 3) : W s = W₁ (equiv s).1 * W₂ (equiv s).2 := by
    let d₁ := flowDiv (embedEdges ι₁ E₁) j₁ (equiv s).1
    let d₂ := flowDiv (embedEdges ι₂ E₂) j₂ (equiv s).2
    have hsum (v) : flowDiv E j s v = d₁ v + d₂ v := by
      simp only [flowDiv, E, j, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        d₁, d₂, equiv, Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd]
      ring
    have hbal : (∀ v, flowDiv E j s v = 0) ↔ (∀ v, d₁ v = 0) ∧ ∀ v, d₂ v = 0 := by
      simp only [hsum]
      constructor
      · intro h
        have hone (v) (hv : v ≠ v₀) : d₁ v = 0 ∧ d₂ v = 0 := by
          by_cases hm : ∃ a, ι₁ a = v
          · obtain ⟨a,ha⟩ := hm
            have h₂ : d₂ v = 0 := embedded_div_outside _ _ _ _ _ (by
              intro z hz
              exact hv (ha ▸ hinter a z (ha.trans hz.symm)))
            exact ⟨by simpa [h₂] using h v, h₂⟩
          · have h₁ : d₁ v = 0 := embedded_div_outside _ _ _ _ _ (not_exists.mp hm)
            exact ⟨h₁, by simpa [h₁] using h v⟩
        exact ⟨vanishes_from_one_exception d₁ v₀ (sum_divergence ..) fun v hv => (hone v hv).1,
          vanishes_from_one_exception d₂ v₀ (sum_divergence ..) fun v hv => (hone v hv).2⟩
      · rintro ⟨h₁,h₂⟩ v
        simp [h₁ v,h₂ v]
    have hbal' := hbal.trans (and_congr (embedded_balanced ι₁ E₁ j₁ (equiv s).1)
      (embedded_balanced ι₂ E₂ j₂ (equiv s).2))
    dsimp only [W,W₁,W₂]
    rw [if_congr hbal' rfl rfl]
    by_cases h₁ : ∀ v, flowDiv E₁ j₁ (equiv s).1 v = 0 <;>
      by_cases h₂ : ∀ v, flowDiv E₂ j₂ (equiv s).2 v = 0 <;> simp only [h₁,h₂]
    all_goals try simp
    simp [b, Fintype.prod_sum_type, equiv]
  have hprod : (∑ s, W s) = (∑ s, W₁ s) * ∑ s, W₂ s := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type (f := fun t : (A → Fin 3) × (B → Fin 3) => W₁ t.1 * W₂ t.2)]
    exact Fintype.sum_equiv equiv _ _ hfactor
  have h := fourier_flow_conservation_theorem E j b
  change (2 : ℝ)^Fintype.card (A ⊕ B) * heteroPartition N E j b = ∑ s, W s at h
  rw [hprod] at h
  change (2 : ℝ)^Fintype.card (A ⊕ B) * heteroPartition N E j b = _ at h
  rw [show (∑ s, W₁ s) = 2^Fintype.card A * heteroPartition n₁ E₁ j₁ b₁ from
    (fourier_flow_conservation_theorem E₁ j₁ b₁).symm,
    show (∑ s, W₂ s) = 2^Fintype.card B * heteroPartition n₂ E₂ j₂ b₂ from
    (fourier_flow_conservation_theorem E₂ j₂ b₂).symm, Fintype.card_sum, pow_add] at h
  apply mul_left_cancel₀ (by positivity : (2 : ℝ)^Fintype.card A * 2^Fintype.card B ≠ 0)
  calc
    _ = _ := h
    _ = _ := by ring

/-- A leaf graft multiplies the partition by one half independently of its label and attenuation. -/
theorem hetero_partition_leaf_graft {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (E : A → Fin n × Fin n) (j : A → ℕ) (b : A → ℝ) (v : Fin n)
    (jLeaf : ℕ) (hLeaf : 0 < jLeaf) (bLeaf : ℝ) :
    let old : Fin n ↪ Fin (n+1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    heteroPartition (n+1)
      (Sum.elim (embedEdges old E) (fun _ : Unit => (v.castSucc, Fin.last n)))
      (Sum.elim j (fun _ => jLeaf)) (Sum.elim b (fun _ => bLeaf)) =
      heteroPartition n E j b * (1/2) := by
  let old : Fin n ↪ Fin (n+1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  let leaf : Fin 2 ↪ Fin (n+1) :=
    ⟨![v.castSucc, Fin.last n], by
      intro i k h
      fin_cases i <;> fin_cases k <;> try rfl
      · have he := congrArg Fin.val h
        simp at he
        exact False.elim (v.isLt.ne he)
      · have he := congrArg Fin.val h
        simp at he
        exact False.elim (v.isLt.ne he.symm)⟩
  let L : Unit → Fin 2 × Fin 2 := fun _ => (0,1)
  have hmeet (a : Fin n) (c : Fin 2) (h : old a = leaf c) : old a = v.castSucc := by
    fin_cases c
    · exact h
    · have he := congrArg Fin.val h
      exact False.elim (a.isLt.ne he)
  have h := articulation_vertex_decoupling old leaf v.castSucc hmeet E L j
    (fun _ => jLeaf) b (fun _ => bLeaf)
  have hL : heteroPartition 2 L (fun _ => jLeaf) (fun _ => bLeaf) = 1/2 := by
    rw [hetero_tree_law_neutral L _ _ (fun _ => hLeaf)]
    · simp
    · intro e
      refine ⟨{0}, by simp [L], by simp [L], ?_⟩
      intro a ha
      exact (ha (Subsingleton.elim _ _)).elim
  rw [hL] at h
  exact h

end

end TongWorld
