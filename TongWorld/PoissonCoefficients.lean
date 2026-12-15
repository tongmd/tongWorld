import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Extracting joint Poisson probabilities

A one-dimensional bound on the remainder of a generating function gives
coefficient convergence for subprobability laws. Fixing the arguments of
the other coordinates produces bounded weights, so the bound applies
successively to each coordinate of a finite count vector.
-/

namespace TongWorld.TemporalSelection

open Filter Set
open scoped Classical Topology BigOperators
noncomputable section

private def pgfRemainder (p : ℕ → ℝ) (G z : ℝ) (k : ℕ) :=
  (G - ∑ i ∈ Finset.range k, p i * z^i) / z^k

/-- Removing lower powers and dividing by the current power leaves the
coefficient plus a nonnegative tail bounded by z. -/
private theorem pgfRemainder_bounds {p : ℕ → ℝ} {M G z : ℝ} (k : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hm : HasSum p M) (hM : M ≤ 1)
    (hz : z ∈ Ioc (0 : ℝ) 1) (hG : HasSum (fun i => p i * z^i) G) :
    pgfRemainder p G z k ∈ Icc (p k) (p k + z) := by
  let f (i : ℕ) := if i < k then p i * z^i else 0
  have hs : HasSum f (∑ i ∈ Finset.range k, p i * z^i) := by
    have h := hasSum_sum_of_ne_finset_zero (f := f) (s := Finset.range k)
      (fun i hi => if_neg (mt Finset.mem_range.mpr hi))
    rwa [Finset.sum_congr rfl (g := fun i => p i * z^i)
      (fun i hi => if_pos (Finset.mem_range.mp hi))] at h
  have hR := (hG.sub hs).div_const (z^k)
  have hP := hasSum_ite_eq k (p k)
  have hz₀ : 0 < z := hz.1
  have hzk : 0 < z^k := pow_pos hz₀ _
  constructor
  · refine hasSum_le ?_ hP hR
    intro i
    rcases lt_trichotomy i k with h | rfl | h
    · simp [f, h, h.ne]
    · simp [f, hzk.ne']
    · simp only [f, if_neg (not_lt.mpr h.le), if_neg h.ne', sub_zero]
      exact div_nonneg (mul_nonneg (hp _) (pow_nonneg hz₀.le _)) hzk.le
  · refine (hasSum_le ?_ hR (hP.add (hm.mul_right z))).trans
      (add_le_add_left (mul_le_of_le_one_left hz₀.le hM) _)
    intro i
    have hpos := mul_nonneg (hp i) hz₀.le
    rcases lt_trichotomy i k with h | rfl | h
    · simpa [f, h, h.ne] using hpos
    · simpa [f, hzk.ne'] using hpos
    · simp only [f, if_neg (not_lt.mpr h.le), if_neg h.ne', sub_zero, zero_add]
      apply (div_le_iff₀ hzk).mpr
      rw [mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz₀.le hz.2 h) (hp _)

/-- Pointwise convergence of generating functions of subprobabilities on the
unit interval implies convergence of every coefficient. -/
theorem pgf_coefficient_limit {p : ℕ → ℕ → ℝ} {q : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hp : ∀ n i, 0 ≤ p n i) (hq : ∀ i, 0 ≤ q i)
    (hF : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1, HasSum (fun i => p n i * z^i) (F n z))
    (hG : ∀ z ∈ Icc (0 : ℝ) 1, HasSum (fun i => q i * z^i) (G z))
    (h1 : ∀ n, F n 1 ≤ 1)
    (hlim : ∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun n => F n z) atTop (𝓝 (G z))) (k : ℕ) :
    Tendsto (fun n => p n k) atTop (𝓝 (q k)) := by
  have hpn (n : ℕ) : HasSum (p n) (F n 1) := by simpa using hF n 1 ⟨zero_le_one, le_rfl⟩
  have hqn : HasSum q (G 1) := by simpa using hG 1 ⟨zero_le_one, le_rfl⟩
  have hG1 := le_of_tendsto (hlim 1 ⟨zero_le_one, le_rfl⟩) (Eventually.of_forall h1)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let z := min 1 (ε / 2)
    have hz : z ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (half_pos hε), min_le_left _ _⟩
    have hsmall : z ≤ ε / 2 := min_le_right _ _
    have hs := tendsto_finset_sum (Finset.range k) (fun i hi =>
      (ih i (Finset.mem_range.mp hi)).mul_const (z^i))
    have hR : Tendsto (fun n => pgfRemainder (p n) (F n z) z k)
        atTop (𝓝 (pgfRemainder q (G z) z k)) :=
      ((hlim z ⟨hz.1.le, hz.2⟩).sub hs).div_const _
    have hq' := pgfRemainder_bounds k hq hqn hG1 hz (hG z ⟨hz.1.le, hz.2⟩)
    filter_upwards [Metric.tendsto_nhds.mp hR (ε / 2) (half_pos hε)] with n hn
    have hp' := pgfRemainder_bounds k (hp n) (hpn n) (h1 n) hz (hF n z ⟨hz.1.le, hz.2⟩)
    rw [Real.dist_eq, abs_lt] at hn ⊢
    constructor <;> linarith only [hsmall, hn.1, hn.2, hq'.1, hq'.2, hp'.1, hp'.2]

/-- Poisson mass, including the degenerate law at mean zero. -/
def poissonCoefficient (μ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-μ) * μ^k / (k.factorial : ℝ)

theorem poissonCoefficient_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    0 ≤ poissonCoefficient μ k := by unfold poissonCoefficient; positivity

private theorem poissonCoefficient_series (μ z : ℝ) :
    HasSum (fun k => poissonCoefficient μ k * z^k) (Real.exp (μ * (z - 1))) := by
  have h : HasSum (fun k : ℕ => (μ*z)^k / (k.factorial : ℝ)) (Real.exp (μ*z)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  rw [mul_sub, mul_one, sub_eq_neg_add, Real.exp_add]
  refine (h.mul_left (Real.exp (-μ))).congr_fun fun k => ?_
  rw [poissonCoefficient, mul_pow, div_mul_eq_mul_div, mul_assoc, ← mul_div_assoc]

theorem poissonCoefficient_hasSum (μ : ℝ) : HasSum (poissonCoefficient μ) 1 := by
  simpa using poissonCoefficient_series μ 1

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

private theorem weighted_poisson_coefficient_limit (W : ∀ n, Ω n → ℝ) (C : ∀ n, Ω n → ℕ)
    (hW : ∀ n w, 0 ≤ W n w) (h1 : ∀ n, ∑ w, W n w ≤ 1)
    {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (hlim : ∀ z ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => ∑ w, W n w * z^(C n w)) atTop (𝓝 (c * Real.exp (μ * (z - 1)))))
    (k : ℕ) :
    Tendsto (fun n => ∑ w, W n w * (if C n w = k then (1 : ℝ) else 0)) atTop
      (𝓝 (c * poissonCoefficient μ k)) := by
  let F (n : ℕ) (z : ℝ) := ∑ w, W n w * z^(C n w)
  let G (z : ℝ) := c * Real.exp (μ * (z - 1))
  refine pgf_coefficient_limit (F := F) (G := G)
    (p := fun n i => ∑ w, W n w * (if C n w = i then (1 : ℝ) else 0))
    (q := fun i => c * poissonCoefficient μ i) ?_ ?_ ?_ ?_ ?_ hlim k
  · exact fun n _ => Finset.sum_nonneg fun w _ => mul_nonneg (hW n w) (by split <;> simp)
  · exact fun i => mul_nonneg hc (poissonCoefficient_nonneg hμ i)
  · intro n z _
    have hs := hasSum_sum (s := Finset.univ) (fun w _ =>
      hasSum_ite_eq (C n w) (W n w * z^(C n w)))
    refine hs.congr_fun fun i => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : C n w = i
    · simp [h]
    · simp [h, Ne.symm h]
  · intro z _
    exact ((poissonCoefficient_series μ z).mul_left c).congr_fun fun i => mul_assoc _ _ _
  · intro n
    simpa [F] using h1 n

private theorem mixed_poisson_limit {ι : Type*} (s : Finset ι)
    (C : ∀ n, Ω n → ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (m : ι → ℕ) (W : ∀ n, Ω n → ℝ) (hW : ∀ n w, 0 ≤ W n w)
    (h1 : ∀ n, ∑ w, W n w ≤ 1) (c : ℝ) (hc : 0 ≤ c)
    (hlim : ∀ z : ι → ℝ, (∀ i, z i ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun n => ∑ w, W n w * ∏ i ∈ s, (z i)^(C n w i)) atTop
        (𝓝 (c * ∏ i ∈ s, Real.exp (μ i * (z i - 1))))) :
    Tendsto (fun n => ∑ w, W n w *
      ∏ i ∈ s, (if C n w i = m i then (1 : ℝ) else 0)) atTop
      (𝓝 (c * ∏ i ∈ s, poissonCoefficient (μ i) (m i))) := by
  induction s using Finset.induction_on generalizing W c with
  | empty => simpa using hlim (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  | @insert j s hj ih =>
    let W' (n : ℕ) (w : Ω n) := W n w * (if C n w j = m j then (1 : ℝ) else 0)
    have hW' (n w) : 0 ≤ W' n w := mul_nonneg (hW n w) (by split <;> simp)
    have h1' (n) : ∑ w, W' n w ≤ 1 := by
      refine (Finset.sum_le_sum ?_).trans (h1 n)
      exact fun w _ => mul_le_of_le_one_right (hW n w) (by split <;> simp)
    have hc' := mul_nonneg hc (poissonCoefficient_nonneg (hμ j) (m j))
    simp_rw [Finset.prod_insert hj, ← mul_assoc]
    refine ih W' hW' h1' _ hc' ?_
    intro z hz
    let R (n) (w : Ω n) := ∏ i ∈ s, (z i)^(C n w i)
    let D := ∏ i ∈ s, Real.exp (μ i * (z i - 1))
    have hr (n w) : 0 ≤ R n w := Finset.prod_nonneg fun i _ => pow_nonneg (hz i).1 _
    have hr1 (n w) : R n w ≤ 1 := Finset.prod_le_one
      (fun i _ => pow_nonneg (hz i).1 _) (fun i _ => pow_le_one₀ (hz i).1 (hz i).2)
    have hD : 0 ≤ D := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    have step (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
        Tendsto (fun n => ∑ w, W n w * R n w * x^(C n w j)) atTop
          (𝓝 (c * D * Real.exp (μ j * (x - 1)))) := by
      let z' := Function.update z j x
      have he (i) (hi : i ∈ s) : z' i = z i :=
        Function.update_of_ne (fun h : i = j => hj (h ▸ hi)) _ _
      have hz' (i) : z' i ∈ Icc (0 : ℝ) 1 := by
        by_cases hi : i = j
        · simpa [z', hi] using hx
        · simpa [z', hi] using hz i
      have ht := hlim z' hz'
      have hR (n w) : (∏ i ∈ s, z' i ^ C n w i) = R n w := by
        exact Finset.prod_congr rfl fun i hi => by rw [he i hi]
      have hD' : (∏ i ∈ s, Real.exp (μ i * (z' i - 1))) = D :=
        Finset.prod_congr rfl fun i hi => by rw [he i hi]
      simp only [Finset.prod_insert hj, hR, hD', show z' j = x from Function.update_self _ _ _,
        ← mul_assoc, mul_right_comm _ (x ^ _) (R _ _),
        mul_right_comm c (Real.exp _) D] at ht
      exact ht
    have hstep := weighted_poisson_coefficient_limit (fun n w => W n w * R n w)
      (fun n w => C n w j) (fun n w => mul_nonneg (hW n w) (hr n w))
      (fun n => (Finset.sum_le_sum (fun w _ => mul_le_of_le_one_right (hW n w) (hr1 n w))).trans
        (h1 n)) (mul_nonneg hc hD) (hμ j) step (m j)
    simp only [mul_right_comm _ (R _ _) _, mul_right_comm c D _] at hstep
    exact hstep

/-- In a finite family, a product of limiting Poisson generating functions
gives the joint point masses, without independence at finite sample size. -/
theorem joint_poisson_coefficient_limit {ι : Type*} [Fintype ι]
    (W : ∀ n, Ω n → ℝ) (C : ∀ n, Ω n → ι → ℕ) (μ : ι → ℝ)
    (hW : ∀ n w, 0 ≤ W n w) (h1 : ∀ n, ∑ w, W n w ≤ 1) (hμ : ∀ i, 0 ≤ μ i)
    (hlim : ∀ z : ι → ℝ, (∀ i, z i ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun n => ∑ w, W n w * ∏ i, (z i)^(C n w i)) atTop
        (𝓝 (∏ i, Real.exp (μ i * (z i - 1))))) (m : ι → ℕ) :
    Tendsto (fun n => ∑ w, if C n w = m then W n w else 0) atTop
      (𝓝 (∏ i, poissonCoefficient (μ i) (m i))) := by
  have h := mixed_poisson_limit Finset.univ C μ hμ m W hW h1 1 zero_le_one
    (fun z hz => by simpa using hlim z hz)
  simpa [Finset.prod_ite_zero, funext_iff, mul_ite] using h

end
end TongWorld.TemporalSelection
