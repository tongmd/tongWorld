import Mathlib

/-! # Static selection
Finite resource-weighted ensembles. The index `n` counts structural constraints,
not physical time. No cosmological assumption is declared as a Lean axiom. -/

namespace TongWorld
open scoped BigOperators Topology
open Filter

/-- Every exact deterministic predictor must refine observational equivalence. -/
theorem observational_refinement {X R A Y : Type*}
    (predict : X → A → Y) (encode : X → R) (decode : R → A → Y)
    (correct : ∀ x a, decode (encode x) a = predict x a)
    {x y : X} (h : encode x = encode y) :
    ∀ a, predict x a = predict y a := by
  intro a
  rw [← correct x a, ← correct y a, h]

/-- A more informative record can reproduce every decision based on a coarser one. -/
theorem decision_refinement {X R S Y : Type*}
    (fine : X → R) (coarse : X → S) (forget : R → S)
    (h : ∀ x, coarse x = forget (fine x)) (policy : S → Y) :
    ∃ policy' : R → Y, ∀ x, policy' (fine x) = policy (coarse x) := by
  refine ⟨policy ∘ forget, ?_⟩
  intro x
  simp [Function.comp_def, h x]

/-- Exact odds ratio for independent static compatibility constraints. -/
theorem static_odds (p q a b : ℝ) (n : ℕ)
    (hq : q ≠ 0) (hb : b ≠ 0) :
    (a * p ^ n) / (b * q ^ n) = (a / b) * (p / q) ^ n := by
  rw [div_pow]
  field_simp [hq, hb]
  <;> ring

/-- Finite weighted normalization, with strictly positive total mass. -/
noncomputable def normalize {ι : Type*} [Fintype ι] (w : ι → ℝ) (i : ι) : ℝ :=
  w i / ∑ j, w j

theorem normalize_sum {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (h : (∑ i, w i) ≠ 0) : ∑ i, normalize w i = 1 := by
  simp only [normalize]
  rw [← Finset.sum_div, div_self h]

/-- Cost and compatibility can be combined into any positive effective weight.
The base measure can be adjusted to realize an arbitrary normalized target. -/
theorem anthropic_nonidentifiability {ι : Type*} [Fintype ι]
    (q w : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, q i = 1) :
    ∃ prior : ι → ℝ,
      (∀ i, 0 ≤ prior i) ∧ (∑ i, prior i = 1) ∧
      (0 < ∑ i, prior i * w i) ∧
      ∀ i, normalize (fun j => prior j * w j) i = q i := by
  classical
  let raw : ι → ℝ := fun i => q i / w i
  let z : ℝ := ∑ i, raw i
  have hraw : ∀ i, 0 ≤ raw i := fun i => div_nonneg (hq i) (hw i).le
  have hi : ∃ i, 0 < q i := by
    by_contra hn
    push_neg at hn
    have hzq : ∀ i, q i = 0 := fun i => le_antisymm (hn i) (hq i)
    simp [hzq] at hs
  obtain ⟨i, hip⟩ := hi
  have hzi : 0 < raw i := div_pos hip (hw i)
  have hz : 0 < z := by
    have hle : raw i ≤ ∑ j, raw j :=
      Finset.single_le_sum (fun j _ => hraw j) (Finset.mem_univ i)
    exact lt_of_lt_of_le hzi hle
  let prior : ι → ℝ := fun i => raw i / z
  have hcancel : ∀ j, prior j * w j = q j / z := by
    intro j
    dsimp [prior, raw]
    field_simp [(hw j).ne', hz.ne']
    <;> ring
  have htotal : ∑ j, prior j * w j = 1 / z := by
    simp_rw [hcancel]
    rw [← Finset.sum_div, hs]
  refine ⟨prior, fun j => div_nonneg (hraw j) hz.le, ?_, ?_, ?_⟩
  · dsimp [prior]
    rw [← Finset.sum_div]
    change z / z = 1
    exact div_self hz.ne'
  · rw [htotal]
    positivity
  · intro j
    simp only [normalize]
    rw [hcancel, htotal]
    field_simp [hz.ne']
    <;> ring

/-- One dominant normalized weight and a finite set of relative competitor weights.
An explicit bound on the posterior deficit, useful even before an asymptotic limit. -/
theorem posterior_deficit_bound {ι : Type*} (s : Finset ι)
    (r : ι → ℝ) (ε : ℝ)
    (hn : ∀ i ∈ s, 0 ≤ r i) (hb : ∀ i ∈ s, r i ≤ ε) :
    1 - 1 / (1 + ∑ i ∈ s, r i) ≤ (s.card : ℝ) * ε := by
  let R : ℝ := ∑ i ∈ s, r i
  have hR : 0 ≤ R := Finset.sum_nonneg hn
  have hsum : R ≤ (s.card : ℝ) * ε := by
    calc
      R ≤ ∑ i ∈ s, ε := Finset.sum_le_sum hb
      _ = (s.card : ℝ) * ε := by simp
  have hpos : 0 < 1 + R := by linarith
  have hd : 1 - 1 / (1 + R) ≤ R := by
    have hfrac : 1 - 1 / (1 + R) = R / (1 + R) := by
      field_simp [hpos.ne']
      <;> ring
    rw [hfrac]
    apply (div_le_iff₀ hpos).2
    nlinarith [sq_nonneg R]
  exact le_trans hd hsum

/-- Exact two-class crystallization: a relative compatibility rate strictly below
one gives asymptotically full weight to the dominant class. -/
theorem two_type_concentration (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) :
    Tendsto (fun n : ℕ => 1 / (1 + r ^ n)) atTop (𝓝 1) := by
  have hp : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr h1
  have hd : Tendsto (fun n : ℕ => 1 + r ^ n) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hp
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [add_zero, div_one] using hc.div hd (by norm_num : (1 : ℝ) + 0 ≠ 0)

/-- Finite sums of vanishing relative weights also vanish. -/
theorem finite_relative_mass_vanishes {ι : Type*} (s : Finset ι)
    (r : ι → ℕ → ℝ) (h : ∀ i ∈ s, Tendsto (r i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, r i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | @insert a s ha ih =>
      have ha0 := h a (Finset.mem_insert_self a s)
      have hs0 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have hsum := ha0.add hs0
      simpa [Finset.sum_insert ha] using hsum

/-- Concentration for an arbitrary finite family once every relative competitor
weight is shown to tend to zero. This is the normalization step of Proposition 3. -/
theorem finite_ratio_concentration {ι : Type*} (s : Finset ι)
    (r : ι → ℕ → ℝ) (h : ∀ i ∈ s, Tendsto (r i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => 1 / (1 + ∑ i ∈ s, r i n)) atTop (𝓝 1) := by
  have hp := finite_relative_mass_vanishes s r h
  have hd : Tendsto (fun n : ℕ => 1 + ∑ i ∈ s, r i n) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hp
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [add_zero, div_one] using hc.div hd (by norm_num : (1 : ℝ) + 0 ≠ 0)

/-- Time-reversal invariance of unnormalized selection weights. -/
theorem reversal_symmetry {W : Type*} (reverse : W → W)
    (base likelihood cost : W → ℝ)
    (hb : ∀ w, base (reverse w) = base w)
    (hl : ∀ w, likelihood (reverse w) = likelihood w)
    (hc : ∀ w, cost (reverse w) = cost w) (w : W) :
    base (reverse w) * Real.exp (-cost (reverse w)) * likelihood (reverse w) =
      base w * Real.exp (-cost w) * likelihood w := by
  rw [hb, hc, hl]

end TongWorld
