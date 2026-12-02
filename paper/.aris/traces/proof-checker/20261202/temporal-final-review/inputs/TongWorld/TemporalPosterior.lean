import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! # Finite observer-conditioned world selection

Repeated compatibility is computed from an actual independent experiment law.
The posterior uses the complete finite world sum. Bounds retain the prior mass
of both classes, including the entropy cost of a rare ordered class.
-/

namespace TongWorld.TemporalSelection
open scoped BigOperators
open Filter

/-- One experiment's success mass, for an explicitly specified event. -/
noncomputable def successMass {A : Type*} [Fintype A]
    (p : A → ℝ) (success : A → Prop) [DecidablePred success] : ℝ :=
  ∑ a, if success a then p a else 0

/-- The likelihood of passing all independent experiments is derived by summing
their actual product law over the conjunction of success events. -/
theorem independent_all_success {A : Type*} [Fintype A]
    (p : A → ℝ) (success : A → Prop) [DecidablePred success] (N : ℕ) :
    (∑ x : Fin N → A, if (∀ i, success (x i)) then
      (∏ i, p (x i)) else 0) = successMass p success ^ N := by
  classical
  have hfactor : ∀ x : Fin N → A,
      (if (∀ i, success (x i)) then (∏ i, p (x i)) else 0) =
        ∏ i, (if success (x i) then p (x i) else 0) := by
    intro x
    by_cases h : ∀ i, success (x i)
    · simp [h]
    · simp only [if_neg h]
      symm
      push_neg at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (a : A) =>
    if success a then p a else 0)]
  simp [successMass]

noncomputable def priorMass {W : Type*} [Fintype W]
    (μ : W → ℝ) (good : W → Prop) [DecidablePred good] : ℝ :=
  ∑ w, if good w then μ w else 0

noncomputable def selectedMass {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good] (N : ℕ) : ℝ :=
  priorMass (fun w => μ w * p w ^ N) good

noncomputable def worldEvidence {W : Type*} [Fintype W]
    (μ p : W → ℝ) (N : ℕ) : ℝ := ∑ w, μ w * p w ^ N

/-- Actual conditional mass of the target class after all N experiments pass. -/
noncomputable def worldPosterior {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good] (N : ℕ) : ℝ :=
  selectedMass μ p good N / worldEvidence μ p N

theorem priorMass_nonneg {W : Type*} [Fintype W]
    (μ : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) : 0 ≤ priorMass μ good := by
  apply Finset.sum_nonneg
  intro w _
  split_ifs <;> simp_all

theorem selectedMass_nonneg {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp : ∀ w, 0 ≤ p w) (N : ℕ) :
    0 ≤ selectedMass μ p good N :=
  priorMass_nonneg _ good (fun w => mul_nonneg (hμ w) (pow_nonneg (hp w) N))

theorem worldEvidence_split {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good] (N : ℕ) :
    worldEvidence μ p N = selectedMass μ p good N +
      selectedMass μ p (fun w => ¬ good w) N := by
  unfold worldEvidence selectedMass priorMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : good w <;> simp [h]

theorem selectedMass_eq_prior {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hp : ∀ w, good w → p w = 1) (N : ℕ) :
    selectedMass μ p good N = priorMass μ good := by
  unfold selectedMass priorMass
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : good w
  · simp [h, hp w h]
  · simp [h]

theorem selectedMass_lower {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (ell : ℝ) (hell : 0 ≤ ell)
    (hp : ∀ w, good w → ell ≤ p w) (N : ℕ) :
    priorMass μ good * ell ^ N ≤ selectedMass μ p good N := by
  unfold selectedMass priorMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  by_cases h : good w
  · simp only [if_pos h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell (hp w h) N) (hμ w)
  · simp [h]

theorem selectedMass_upper {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp0 : ∀ w, 0 ≤ p w)
    (r : ℝ) (hp : ∀ w, good w → p w ≤ r) (N : ℕ) :
    selectedMass μ p good N ≤ priorMass μ good * r ^ N := by
  unfold selectedMass priorMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  by_cases h : good w
  · simp only [if_pos h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp0 w) (hp w h) N) (hμ w)
  · simp [h]

/-- In the exact target class, the posterior retains the full bad-world sum. -/
theorem worldPosterior_exact_split {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hp : ∀ w, good w → p w = 1) (N : ℕ) :
    worldPosterior μ p good N = priorMass μ good /
      (priorMass μ good + selectedMass μ p (fun w => ¬ good w) N) := by
  rw [worldPosterior, worldEvidence_split μ p good,
    selectedMass_eq_prior μ p good hp]

theorem worldPosterior_lower_bound {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp0 : ∀ w, 0 ≤ p w)
    (hG : 0 < priorMass μ good) (r : ℝ)
    (hgood : ∀ w, good w → p w = 1)
    (hbad : ∀ w, ¬ good w → p w ≤ r) (N : ℕ) :
    priorMass μ good / (priorMass μ good +
      priorMass μ (fun w => ¬ good w) * r ^ N) ≤
        worldPosterior μ p good N := by
  rw [worldPosterior_exact_split μ p good hgood]
  apply div_le_div_of_nonneg_left hG.le
  · exact add_pos_of_pos_of_nonneg hG
      (selectedMass_nonneg μ p _ hμ hp0 N)
  · exact add_le_add_left (selectedMass_upper μ p _ hμ hp0 r hbad N) _

theorem worldEvidence_pos_of_good_lower {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp0 : ∀ w, 0 ≤ p w)
    (hG : 0 < priorMass μ good) (ell : ℝ) (hell : 0 < ell)
    (hgood : ∀ w, good w → ell ≤ p w) (N : ℕ) :
    0 < worldEvidence μ p N := by
  rw [worldEvidence_split μ p good]
  apply add_pos_of_pos_of_nonneg
  · exact (mul_pos hG (pow_pos hell N)).trans_le
      (selectedMass_lower μ p good hμ ell hell.le hgood N)
  · exact selectedMass_nonneg μ p _ hμ hp0 N

theorem worldPosterior_mem_unitInterval {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp0 : ∀ w, 0 ≤ p w)
    (N : ℕ) (hevidence : 0 < worldEvidence μ p N) :
    0 ≤ worldPosterior μ p good N ∧ worldPosterior μ p good N ≤ 1 := by
  constructor
  · exact div_nonneg (selectedMass_nonneg μ p good hμ hp0 N) hevidence.le
  · apply (div_le_one hevidence).2
    rw [worldEvidence_split μ p good]
    exact le_add_of_nonneg_right (selectedMass_nonneg μ p _ hμ hp0 N)

/-- A positive success-rate separation survives arbitrary prior weights and
imperfect target-class performance. -/
theorem worldPosterior_robust_deficit {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp0 : ∀ w, 0 ≤ p w)
    (hG : 0 < priorMass μ good) (ell r : ℝ) (hell : 0 < ell)
    (hgood : ∀ w, good w → ell ≤ p w)
    (hbad : ∀ w, ¬ good w → p w ≤ r) (N : ℕ) :
    0 ≤ 1 - worldPosterior μ p good N ∧
      1 - worldPosterior μ p good N ≤
        (priorMass μ (fun w => ¬ good w) / priorMass μ good) * (r / ell) ^ N := by
  let a := selectedMass μ p good N
  let b := selectedMass μ p (fun w => ¬ good w) N
  have hb0 : 0 ≤ b := selectedMass_nonneg μ p _ hμ hp0 N
  have ha : priorMass μ good * ell ^ N ≤ a :=
    selectedMass_lower μ p good hμ ell hell.le hgood N
  have hbase : 0 < priorMass μ good * ell ^ N := mul_pos hG (pow_pos hell N)
  have hab : 0 < a + b := add_pos_of_pos_of_nonneg (hbase.trans_le ha) hb0
  have he : 1 - worldPosterior μ p good N = b / (a + b) := by
    rw [worldPosterior, worldEvidence_split μ p good]
    change 1 - a / (a + b) = b / (a + b)
    field_simp
  rw [he]
  refine ⟨div_nonneg hb0 hab.le, ?_⟩
  calc
    b / (a + b) ≤ b / (priorMass μ good * ell ^ N) :=
      div_le_div_of_nonneg_left hb0 hbase (ha.trans (le_add_of_nonneg_right hb0))
    _ ≤ (priorMass μ (fun w => ¬ good w) * r ^ N) /
        (priorMass μ good * ell ^ N) :=
      div_le_div_of_nonneg_right (selectedMass_upper μ p _ hμ hp0 r hbad N) hbase.le
    _ = (priorMass μ (fun w => ¬ good w) / priorMass μ good) * (r / ell) ^ N := by
      rw [div_pow]
      ring

theorem worldPosterior_deficit {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp0 : ∀ w, 0 ≤ p w)
    (hG : 0 < priorMass μ good) (r : ℝ)
    (hgood : ∀ w, good w → p w = 1)
    (hbad : ∀ w, ¬ good w → p w ≤ r) (N : ℕ) :
    0 ≤ 1 - worldPosterior μ p good N ∧
      1 - worldPosterior μ p good N ≤
        (priorMass μ (fun w => ¬ good w) / priorMass μ good) * r ^ N := by
  simpa using worldPosterior_robust_deficit μ p good hμ hp0 hG 1 r zero_lt_one
    (fun w hw => (hgood w hw).ge) hbad N

theorem worldPosterior_tendsto_one {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp0 : ∀ w, 0 ≤ p w)
    (hG : 0 < priorMass μ good) (ell r : ℝ) (hell : 0 < ell)
    (hr0 : 0 ≤ r) (hr : r < ell)
    (hgood : ∀ w, good w → ell ≤ p w)
    (hbad : ∀ w, ¬ good w → p w ≤ r) :
    Tendsto (fun N : ℕ => worldPosterior μ p good N) atTop (nhds 1) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr0 hell.le) ((div_lt_one hell).2 hr)
  have htail : Tendsto
      (fun N : ℕ => (priorMass μ (fun w => ¬ good w) / priorMass μ good) *
        (r / ell) ^ N) atTop (nhds 0) := by
    simpa using hpow.const_mul (priorMass μ (fun w => ¬ good w) / priorMass μ good)
  have hdef : Tendsto (fun N : ℕ => 1 - worldPosterior μ p good N) atTop (nhds 0) :=
    squeeze_zero
      (fun N => (worldPosterior_robust_deficit μ p good hμ hp0 hG ell r hell
        hgood hbad N).1)
      (fun N => (worldPosterior_robust_deficit μ p good hμ hp0 hG ell r hell
        hgood hbad N).2) htail
  have hf := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hdef
  convert hf using 1
  · funext N
    ring
  · norm_num

end TongWorld.TemporalSelection
