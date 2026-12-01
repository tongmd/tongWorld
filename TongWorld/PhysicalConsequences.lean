import Mathlib

/-! # Finite calibration and physical consequences

These results construct graph clock calibration, verify finite graph precision
matrices, and solve the scalar auxiliary-scale minimizations used in the paper.
Continuum limits and field reconstructions remain separate mathematical claims. -/

namespace TongWorld
open scoped BigOperators

/-- Multiplicative clock calibration along an actual graph walk. -/
noncomputable def walkCalibration {V : Type*} {G : SimpleGraph V}
    (r : V → V → ℝ) {u v : V} : G.Walk u v → ℝ
  | .nil => 1
  | .cons' u v _ _ p => r u v * walkCalibration r p

private theorem walkCalibration_pos {V : Type*} {G : SimpleGraph V}
    (r : V → V → ℝ) (hr : ∀ u v, G.Adj u v → 0 < r u v)
    {u v : V} (p : G.Walk u v) : 0 < walkCalibration r p := by
  induction p with
  | nil => norm_num [walkCalibration]
  | @cons u v w h p ih => exact mul_pos (hr u v h) ih

private theorem walkCalibration_append {V : Type*} {G : SimpleGraph V}
    (r : V → V → ℝ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkCalibration r (p.append q) = walkCalibration r p * walkCalibration r q := by
  induction p with
  | nil => simp [walkCalibration]
  | cons h p ih => simp [walkCalibration, ih, mul_assoc]

private theorem walkCalibration_potential {V : Type*} {G : SimpleGraph V}
    (r : V → V → ℝ) (s : V → ℝ) (hs : ∀ v, 0 < s v)
    (hr : ∀ u v, G.Adj u v → r u v = s v / s u)
    {u v : V} (p : G.Walk u v) : walkCalibration r p = s v / s u := by
  induction p with
  | nil => simp [walkCalibration, (hs _).ne']
  | @cons u v w h p ih =>
    simp only [walkCalibration, hr u v h, ih]
    field_simp [(hs u).ne', (hs v).ne']
    ring

/-- Trivial multiplicative holonomy on every closed walk is equivalent to
positive vertex clock units. Connectedness is used to construct a potential.
The condition on two-edge loops also forces reciprocal edge calibrations. -/
theorem clock_calibration_iff_trivial_holonomy {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (r : V → V → ℝ)
    (hr : ∀ u v, G.Adj u v → 0 < r u v) :
    (∀ v (p : G.Walk v v), walkCalibration r p = 1) ↔
      ∃ s : V → ℝ, (∀ v, 0 < s v) ∧
        ∀ u v, G.Adj u v → r u v = s v / s u := by
  classical
  constructor
  · intro hloop
    let root : V := Classical.choice hc.nonempty
    let p : ∀ v, G.Walk root v := fun v => Classical.choice (hc root v)
    let s : V → ℝ := fun v => walkCalibration r (p v)
    have hs : ∀ v, 0 < s v := fun v => walkCalibration_pos r hr (p v)
    refine ⟨s, hs, ?_⟩
    intro u v huv
    have hback := walkCalibration_pos r hr (p v).reverse
    have h₀ := hloop root ((p v).append (p v).reverse)
    have h₁ := hloop root ((p u).append (.cons huv (p v).reverse))
    rw [walkCalibration_append] at h₀ h₁
    change s v * walkCalibration r (p v).reverse = 1 at h₀
    change s u * (r u v * walkCalibration r (p v).reverse) = 1 at h₁
    have he : r u v * s u = s v := by
      apply mul_right_cancel₀ hback.ne'
      nlinarith [h₀, h₁]
    exact (eq_div_iff (hs u).ne').2 he
  · rintro ⟨s, hs, hr⟩ v p
    rw [walkCalibration_potential r s hs hr p, div_self (hs v).ne']

/-- The graph Gaussian precision matrix `α I + β L`. -/
noncomputable def graphPrecision {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun _ => α) + β • G.lapMatrix ℝ

/-- Positive mass and nonnegative smoothness make the actual graph precision
and its inverse positive definite. Its determinant is positive as required by
finite Gaussian normalization; connectedness is unnecessary when `α > 0`. -/
theorem graph_precision_and_inverse_positive {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) :
    (graphPrecision G α β).PosDef ∧
      (graphPrecision G α β)⁻¹.PosDef ∧ 0 < (graphPrecision G α β).det := by
  have hL := G.posSemidef_lapMatrix ℝ
  have hbL : (β • G.lapMatrix ℝ).PosSemidef := by
    constructor
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial]
      rw [hL.1]
    · intro x
      rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
      exact mul_nonneg hβ (hL.2 x)
  have hP : (graphPrecision G α β).PosDef :=
    (Matrix.PosDef.diagonal (fun _ => hα)).add_posSemidef hbL
  exact ⟨hP, hP.inv, hP.det_pos⟩

/-- A zero-energy mode of the graph Dirichlet form is constant exactly along
connected components; for a connected graph this characterizes one common mode. -/
theorem connected_graph_zero_energy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (x : V → ℝ) :
    Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x = 0 ↔
      ∀ u v, x u = x v := by
  rw [G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable]
  exact ⟨fun h u v => h u v (hc u v), fun h u v _ => h u v⟩

/-- The Laplace resolvent identity for every positive scalar graph eigenmode,
with the improper integral and integrability both explicit. -/
theorem positive_mode_resolvent (a : ℝ) (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun s : ℝ => Real.exp (-a * s)) (Set.Ioi 0) ∧
      (∫ s : ℝ in Set.Ioi 0, Real.exp (-a * s)) = a⁻¹ := by
  constructor
  · exact integrableOn_exp_mul_Ioi (by linarith) 0
  · simpa using integral_exp_mul_Ioi (a := -a) (by linarith) 0

/-- Auxiliary lapse elimination is a global inequality, with its exact
equality condition. When `a=0`, a positive lapse cannot attain the infimum. -/
theorem positive_lapse_bound (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (he : 0 < e) :
    2 * Real.sqrt (a * b) ≤ a / e + b * e ∧
      (a / e + b * e = 2 * Real.sqrt (a * b) ↔ a = b * e ^ 2) := by
  have hx : 0 ≤ a / e := div_nonneg ha he.le
  have hy : 0 < b * e := mul_pos hb he
  have hxy : (a / e) * (b * e) = a * b := by field_simp; ring
  have hs := Real.sq_sqrt (mul_nonneg ha hb.le)
  have hs0 := Real.sqrt_nonneg (a * b)
  have hbound : 2 * Real.sqrt (a * b) ≤ a / e + b * e := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    nlinarith [sq_nonneg (a / e - b * e)]
  refine ⟨hbound, ?_⟩
  constructor
  · intro heq
    have hz : (a / e - b * e) ^ 2 = 0 := by nlinarith
    have hd := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have heq' := (div_eq_iff he.ne').1 hd
    nlinarith
  · intro heq
    have hd : a / e = b * e := (div_eq_iff he.ne').2 (by nlinarith)
    have hroot : Real.sqrt (a * b) = b * e := by nlinarith
    rw [hd, hroot]
    ring

/-- The positive lapse minimizing `a/e + b e`, for a nonzero kinetic term. -/
theorem positive_lapse_minimizer (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let e := Real.sqrt (a / b)
    0 < e ∧ a / e + b * e = 2 * Real.sqrt (a * b) ∧
      ∀ e' : ℝ, 0 < e' → a / e + b * e ≤ a / e' + b * e' := by
  dsimp only
  have he := Real.sqrt_pos.2 (div_pos ha hb)
  have hs := Real.sq_sqrt (div_nonneg ha.le hb.le)
  have hab : a = b * Real.sqrt (a / b) ^ 2 := by
    rw [hs]
    field_simp
  have heq := (positive_lapse_bound a b _ ha.le hb he).2.mpr hab
  refine ⟨he, heq, ?_⟩
  intro e' he'
  rw [heq]
  exact (positive_lapse_bound a b e' ha.le hb he').1

/-- Spectral rank-selection objective: each retained mode pays the penalty,
and each discarded mode pays its squared residual weight. -/
noncomputable def spectralSubsetCost {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (η : ℝ) (S : Finset I) : ℝ :=
  ∑ i, if i ∈ S then η else w i

/-- The per-mode objective is exactly discarded squared error plus rank cost. -/
theorem spectralSubsetCost_eq_residual {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (η : ℝ) (S : Finset I) :
    spectralSubsetCost w η S = (∑ i ∈ Finset.univ \ S, w i) + η * S.card := by
  classical
  simp [spectralSubsetCost, Finset.sum_ite, Finset.filter_not,
    Finset.filter_mem_eq_inter, mul_comm, add_comm]

/-- Complete finite spectral threshold rule, including all tie minimizers.
Taking `w i = (singularValue i)^2` gives the scalar optimization remaining
after Eckart--Young; the matrix approximation theorem is not asserted here. -/
theorem spectral_subset_threshold {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (η : ℝ) :
    let T := Finset.univ.filter (fun i => η < w i)
    ∀ S : Finset I,
      spectralSubsetCost w η T ≤ spectralSubsetCost w η S ∧
      (spectralSubsetCost w η S = spectralSubsetCost w η T ↔
        ∀ i, (w i < η → i ∉ S) ∧ (η < w i → i ∈ S)) := by
  classical
  dsimp only
  let T := Finset.univ.filter (fun i => η < w i)
  intro S
  have hT (i : I) : i ∈ T ↔ η < w i := by simp [T]
  have hpoint (i : I) : (if i ∈ T then η else w i) ≤
      (if i ∈ S then η else w i) := by
    by_cases ht : η < w i <;> by_cases hs : i ∈ S <;>
      simp [hT i, ht, hs] <;> linarith
  change spectralSubsetCost w η T ≤ spectralSubsetCost w η S ∧ _
  refine ⟨Finset.sum_le_sum (fun i _ => hpoint i), ?_⟩
  constructor
  · intro heq i
    constructor
    · intro hi hs
      have hgt : spectralSubsetCost w η T < spectralSubsetCost w η S := by
        apply Finset.sum_lt_sum (fun j _ => hpoint j)
        refine ⟨i, Finset.mem_univ i, ?_⟩
        simp [hT i, not_lt.mpr hi.le, hs, hi]
      linarith
    · intro hi
      by_contra hs
      have hgt : spectralSubsetCost w η T < spectralSubsetCost w η S := by
        apply Finset.sum_lt_sum (fun j _ => hpoint j)
        refine ⟨i, Finset.mem_univ i, ?_⟩
        simp [hT i, hi, hs]
      linarith
  · intro h
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : η < w i
    · simp [hT i, hi, (h i).2 hi]
    · by_cases hs : i ∈ S
      · have he : w i = η := by
          by_contra he
          exact (h i).1 (lt_of_le_of_ne (le_of_not_gt hi) he) hs
        simp [hT i, hi, hs, he]
      · simp [hT i, hi, hs]

/-- Gaussian-path negative-log cost, apart from its additive constant. -/
noncomputable def heatPathCost (a b c s : ℝ) : ℝ := a / s + b * s + c * Real.log s

/-- Its positive stationary scale; in the paper `a=r²/(4D)`, `b=λ`, `c=d/2`. -/
noncomputable def heatSaddle (a b c : ℝ) : ℝ :=
  (Real.sqrt (c ^ 2 + 4 * b * a) - c) / (2 * b)

private theorem heatSaddle_parameters (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    0 < heatSaddle a b c ∧ b * (heatSaddle a b c) ^ 2 + c * heatSaddle a b c = a := by
  have hp : 0 < 4 * b * a := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 * b * a by positivity)
  have hs0 := Real.sqrt_nonneg (c ^ 2 + 4 * b * a)
  have hgt : c < Real.sqrt (c ^ 2 + 4 * b * a) := by nlinarith
  constructor
  · exact div_pos (sub_pos.mpr hgt) (by positivity)
  · unfold heatSaddle
    field_simp
    nlinarith

private theorem heat_minimum_of_stationary (a b c s : ℝ)
    (hb : 0 < b) (hc : 0 ≤ c) (hs : 0 < s)
    (hstat : b * s ^ 2 + c * s = a) (x : ℝ) (hx : 0 < x) :
    heatPathCost a b c s ≤ heatPathCost a b c x ∧
      (heatPathCost a b c x = heatPathCost a b c s ↔ x = s) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs hx)
  rw [Real.log_div hs.ne' hx.ne'] at hlog
  have hnonneg : 0 ≤ c * (Real.log x - Real.log s + s / x - 1) :=
    mul_nonneg hc (by linarith)
  have hgap : heatPathCost a b c x - heatPathCost a b c s =
      b * (x - s) ^ 2 / x + c * (Real.log x - Real.log s + s / x - 1) := by
    unfold heatPathCost
    rw [← hstat]
    field_simp
    ring
  have hfirst : 0 ≤ b * (x - s) ^ 2 / x := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hpos : 0 < b * (x - s) ^ 2 / x :=
      div_pos (mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hx
    linarith
  · rintro rfl
    rfl

/-- The advertised heat-kernel saddle is the unique global minimizer on all
positive scales, not just a solution of a derivative equation. -/
theorem heat_saddle_unique_minimum (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    0 < heatSaddle a b c ∧ ∀ x : ℝ, 0 < x →
      heatPathCost a b c (heatSaddle a b c) ≤ heatPathCost a b c x ∧
      (heatPathCost a b c x = heatPathCost a b c (heatSaddle a b c) ↔
        x = heatSaddle a b c) := by
  obtain ⟨hs, hstat⟩ := heatSaddle_parameters a b c ha hb hc
  exact ⟨hs, fun x hx => heat_minimum_of_stationary a b c _ hb hc hs hstat x hx⟩

/-- The weighted consensus vector field used for the candidate field speeds. -/
noncomputable def consensusFlow {I : Type*} [Fintype I]
    (w : I → I → ℝ) (c : I → ℝ) (i : I) : ℝ :=
  ∑ j, w i j * (c j - c i)

private theorem consensus_sum_zero {I : Type*} [Fintype I]
    (w : I → I → ℝ) (c : I → ℝ) (hw : ∀ i j, w i j = w j i) :
    ∑ i, consensusFlow w c i = 0 := by
  have hs : (∑ i, ∑ j, w i j * c j) = ∑ i, ∑ j, w i j * c i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hw j i]
  simp only [consensusFlow, mul_sub, Finset.sum_sub_distrib]
  rw [hs, sub_self]

private theorem consensus_energy_identity {I : Type*} [Fintype I]
    (w : I → I → ℝ) (c : I → ℝ) (hw : ∀ i j, w i j = w j i) :
    ∑ i, 2 * c i * consensusFlow w c i =
      -(∑ i, ∑ j, w i j * (c i - c j) ^ 2) := by
  let A : ℝ := ∑ i, ∑ j, c i * w i j * (c j - c i)
  have hswap : A = ∑ i, ∑ j, c j * w i j * (c i - c j) := by
    dsimp [A]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hw j i]
  have hform : (∑ i, 2 * c i * consensusFlow w c i) = 2 * A := by
    dsimp [consensusFlow, A]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hform, two_mul]
  calc
    A + A = A + ∑ i, ∑ j, c j * w i j * (c i - c j) := congrArg (A + ·) hswap
    _ = ∑ i, ∑ j, (c i * w i j * (c j - c i) +
        c j * w i j * (c i - c j)) := by
      dsimp [A]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
    _ = _ := by
      simp_rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Every actual solution of the symmetric nonnegative weighted consensus
ODE conserves its total (hence its mean) and has nonincreasing squared norm.
This proves conservation and dissipation; exponential rates require a gap. -/
theorem consensus_conservation_and_dissipation {I : Type*} [Fintype I]
    (w : I → I → ℝ) (c : ℝ → I → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hODE : ∀ t i, HasDerivAt (fun s => c s i) (consensusFlow w (c t) i) t) :
    (∀ s t, (∑ i, c s i) = ∑ i, c t i) ∧
      Antitone (fun t => ∑ i, (c t i) ^ 2) := by
  have hmass (t : ℝ) : HasDerivAt (fun s => ∑ i, c s i) 0 t := by
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => hODE t i)
    simpa only [consensus_sum_zero w (c t) hsym] using h
  have henergy (t : ℝ) : HasDerivAt (fun s => ∑ i, (c s i) ^ 2)
      (-(∑ i, ∑ j, w i j * (c t i - c t j) ^ 2)) t := by
    have hi (i : I) : HasDerivAt (fun s => (c s i) ^ 2)
        (2 * c t i * consensusFlow w (c t) i) t := by
      simpa using (hODE t i).pow 2
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => hi i)
    simpa only [consensus_energy_identity w (c t) hsym] using h
  constructor
  · exact is_const_of_deriv_eq_zero (fun t => (hmass t).differentiableAt)
      (fun t => (hmass t).deriv)
  · apply antitone_of_deriv_nonpos (fun t => (henergy t).differentiableAt)
    intro t
    rw [(henergy t).deriv]
    apply neg_nonpos.mpr
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw i j) (sq_nonneg _)

end TongWorld


/-! A finite product Bernoulli model for the clock detector calibration.
The sample space and all probabilities are constructed, not assumed moments. -/
noncomputable section
namespace TongWorld.FiniteClock

open scoped BigOperators

/-- A sequence of `N` Bernoulli outcomes. -/
def Trials : ℕ → Type
  | 0 => Unit
  | N + 1 => Bool × Trials N

instance trialsFintype (N : ℕ) : Fintype (Trials N) := by
  induction N with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ N ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Bool × Trials N))

/-- Independent Bernoulli product probability of a concrete sequence. -/
def weight (q : ℝ) : (N : ℕ) → Trials N → ℝ
  | 0, _ => 1
  | N + 1, ω => (if ω.1 then q else 1 - q) * weight q N ω.2

/-- Total number of clicks in the sequence. -/
def clicks : (N : ℕ) → Trials N → ℝ
  | 0, _ => 0
  | N + 1, ω => (if ω.1 then 1 else 0) + clicks N ω.2

/-- Expectation under the explicit finite product probability. -/
def expect (q : ℝ) (N : ℕ) (f : Trials N → ℝ) : ℝ :=
  ∑ ω, weight q N ω * f ω

/-- Probability of an event, as a finite sum of its point masses. -/
def probability (q : ℝ) (N : ℕ) (A : Trials N → Prop) [DecidablePred A] : ℝ :=
  expect q N (fun ω => if A ω then 1 else 0)

/-- Variance is the expected squared centered deviation. -/
def variance (q : ℝ) (N : ℕ) (f : Trials N → ℝ) : ℝ :=
  expect q N (fun ω => (f ω - expect q N f) ^ 2)

private lemma expect_succ (q : ℝ) (N : ℕ) (f : Trials (N+1) → ℝ) :
    expect q (N+1) f = (1-q) * expect q N (fun ω => f (false, ω)) +
      q * expect q N (fun ω => f (true, ω)) := by
  unfold expect
  change (∑ ω : Bool × Trials N, weight q (N+1) ω * f ω) = _
  rw [Fintype.sum_prod_type]
  simp [weight, Finset.mul_sum, mul_assoc, add_comm]

private lemma expect_add (q : ℝ) (N : ℕ) (f g : Trials N → ℝ) :
    expect q N (fun ω => f ω + g ω) = expect q N f + expect q N g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

private lemma expect_mul (q c : ℝ) (N : ℕ) (f : Trials N → ℝ) :
    expect q N (fun ω => c * f ω) = c * expect q N f := by
  simp [expect, Finset.mul_sum, mul_left_comm]

private lemma expect_one (q : ℝ) (N : ℕ) : expect q N (fun _ => 1) = 1 := by
  induction N with
  | zero => simp [expect, weight, Trials]
  | succ N ih => rw [expect_succ, ih]; ring

private lemma weight_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) (ω : Trials N) :
    0 ≤ weight q N ω := by
  induction N with
  | zero => simp [weight]
  | succ N ih =>
    simp only [weight]
    apply mul_nonneg _ (ih ω.2)
    split <;> linarith

private lemma total_probability (q : ℝ) (N : ℕ) : ∑ ω, weight q N ω = 1 := by
  simpa [expect] using expect_one q N

private lemma expect_const (q c : ℝ) (N : ℕ) : expect q N (fun _ => c) = c := by
  simpa using (expect_mul q c N (fun _ => 1)).trans (by rw [expect_one, mul_one])

private lemma expect_clicks (q : ℝ) (N : ℕ) : expect q N (clicks N) = N*q := by
  induction N with
  | zero => simp [expect, weight, clicks, Trials]
  | succ N ih =>
    rw [expect_succ]
    simp only [clicks, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [expect_add, expect_const, ih]
    push_cast
    ring

private lemma expect_clicks_sq (q : ℝ) (N : ℕ) :
    expect q N (fun ω => (clicks N ω)^2) = (N*q)^2 + N*q*(1-q) := by
  induction N with
  | zero => simp [expect, weight, clicks, Trials]
  | succ N ih =>
    rw [expect_succ]
    simp only [clicks, Bool.false_eq_true, ↓reduceIte, zero_add]
    have h : (fun ω : Trials N => (1 + clicks N ω)^2) =
        (fun ω => 1 + 2 * clicks N ω + (clicks N ω)^2) := by funext ω; ring
    rw [h, expect_add, expect_add, expect_const, expect_mul, expect_clicks, ih]
    push_cast
    ring

private lemma variance_eq (q : ℝ) (N : ℕ) (f : Trials N → ℝ) :
    variance q N f = expect q N (fun ω => (f ω)^2) - (expect q N f)^2 := by
  unfold variance
  have h : (fun ω => (f ω - expect q N f)^2) =
      (fun ω => (f ω)^2 + (-2 * expect q N f) * f ω + (expect q N f)^2) := by
    funext ω; ring
  rw [h, expect_add, expect_add, expect_const, expect_mul]
  ring

private lemma variance_clicks (q : ℝ) (N : ℕ) : variance q N (clicks N) = N*q*(1-q) := by
  rw [variance_eq, expect_clicks_sq, expect_clicks]
  ring

/-- `m` detectors each receive `n` trials; concatenating gives `m*n` trials. -/
def estimate (m n : ℕ) (q : ℝ) (ω : Trials (m*n)) : ℝ := clicks (m*n) ω / (m*q)

private theorem estimate_unbiased (m n : ℕ) (q : ℝ) (hm : 0 < m) (hq : 0 < q) :
    expect q (m*n) (estimate m n q) = n := by
  unfold estimate
  simp_rw [div_eq_mul_inv, mul_comm _ (↑m * q)⁻¹]
  rw [expect_mul, expect_clicks]
  push_cast
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp
  ring

private lemma variance_mul (q c : ℝ) (N : ℕ) (f : Trials N → ℝ) :
    variance q N (fun ω => c*f ω) = c^2 * variance q N f := by
  rw [variance_eq, expect_mul]
  have h : (fun ω => (c*f ω)^2) = (fun ω => c^2*(f ω)^2) := by funext ω; ring
  rw [h, expect_mul, variance_eq]
  ring

private theorem estimate_variance (m n : ℕ) (q : ℝ) (hm : 0 < m) (hq : 0 < q) :
    variance q (m*n) (estimate m n q) = n*(1-q)/(m*q) := by
  unfold estimate
  simp_rw [div_eq_mul_inv, mul_comm _ (↑m * q)⁻¹]
  rw [variance_mul, variance_clicks]
  push_cast
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp
  ring


/-- Every subset of the finite sample space is measurable. -/
instance trialsMeasurableSpace (N : ℕ) : MeasurableSpace (Trials N) := ⊤
instance trialsMeasurableSingletonClass (N : ℕ) :
    MeasurableSingletonClass (Trials N) := ⟨fun _ => trivial⟩

/-- The explicit Bernoulli product weights define an actual Mathlib PMF. -/
def pmf (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) : PMF (Trials N) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (weight q N ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => weight_nonneg q hq0 hq1 N ω),
      total_probability]
    simp)

private lemma integral_eq_expect (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ)
    (f : Trials N → ℝ) :
    (∫ ω, f ω ∂(pmf q hq0 hq1 N).toMeasure) = expect q N f := by
  rw [PMF.integral_eq_sum]
  simp [pmf, expect, ENNReal.toReal_ofReal (weight_nonneg q hq0 hq1 N _)]

private lemma measure_variance_eq (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ)
    (f : Trials N → ℝ) :
    ProbabilityTheory.variance f (pmf q hq0 hq1 N).toMeasure = variance q N f := by
  rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite f).aemeasurable]
  simp only [integral_eq_expect]
  rfl

/-- Calibration is unbiased under the constructed product probability measure. -/
theorem detector_integral (m n : ℕ) (q : ℝ) (hm : 0 < m) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫ ω, estimate m n q ω ∂(pmf q hq.le hq1 (m*n)).toMeasure) = n := by
  rw [integral_eq_expect, estimate_unbiased m n q hm hq]

/-- The actual Mathlib variance of the calibrated detector estimator. -/
theorem detector_variance (m n : ℕ) (q : ℝ) (hm : 0 < m) (hq : 0 < q) (hq1 : q ≤ 1) :
    ProbabilityTheory.variance (estimate m n q) (pmf q hq.le hq1 (m*n)).toMeasure =
      n*(1-q)/(m*q) := by
  rw [measure_variance_eq, estimate_variance m n q hm hq]


/-- The relative mean-square calibration error, requiring positive true time. -/
private theorem detector_relative_mse (m n : ℕ) (q : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫ ω, ((estimate m n q ω - n) / n)^2 ∂(pmf q hq.le hq1 (m*n)).toMeasure) =
      (1-q)/(m*n*q) := by
  rw [integral_eq_expect]
  have h : (fun ω => ((estimate m n q ω - n) / n)^2) =
      (fun ω => ((n : ℝ)⁻¹)^2 *
        (estimate m n q ω - expect q (m*n) (estimate m n q))^2) := by
    funext ω
    rw [estimate_unbiased m n q hm hq]
    ring
  rw [h, expect_mul]
  change ((n : ℝ)⁻¹)^2 * variance q (m*n) (estimate m n q) = _
  rw [estimate_variance m n q hm hq]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp
  ring

/-- Root-mean-square fractional error is the paper's claimed scaling. -/
theorem detector_relative_rms (m n : ℕ) (q : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    Real.sqrt (∫ ω, ((estimate m n q ω - n) / n)^2
      ∂(pmf q hq.le hq1 (m*n)).toMeasure) = Real.sqrt ((1-q)/(m*n*q)) := by
  rw [detector_relative_mse m n q hm hn hq hq1]

private lemma memLp_trials (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ)
    (f : Trials N → ℝ) : MeasureTheory.MemLp f 2 (pmf q hq0 hq1 N).toMeasure := by
  apply MeasureTheory.MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable
    (∑ ω, ‖f ω‖)
  apply Filter.Eventually.of_forall
  intro ω
  exact Finset.single_le_sum (fun x _ => norm_nonneg (f x)) (Finset.mem_univ ω)

/-- Chebyshev's finite-sample guarantee for fractional clock accuracy. -/
private theorem detector_chebyshev (m n : ℕ) (q ε : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε) :
    (pmf q hq.le hq1 (m*n)).toMeasure
        {ω | ε * n ≤ |estimate m n q ω - n|} ≤
      ENNReal.ofReal ((1-q)/(m*n*q*ε^2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq
    (memLp_trials q hq.le hq1 (m*n) (estimate m n q)) (mul_pos hε hnR)
  rw [detector_integral m n q hm hq hq1, detector_variance m n q hm hq hq1] at h
  have heq : (n*(1-q)/(m*q))/(ε*n)^2 = (1-q)/(m*n*q*ε^2) := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
    field_simp
    ring
  rwa [heq] at h

/-- The same accuracy guarantee stated directly in fractional-error units. -/
theorem detector_fractional_chebyshev (m n : ℕ) (q ε : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε) :
    (pmf q hq.le hq1 (m*n)).toMeasure
        {ω | ε ≤ |(estimate m n q ω - n) / n|} ≤
      ENNReal.ofReal ((1-q)/(m*n*q*ε^2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [abs_div, abs_of_pos hnR, le_div_iff₀ hnR] using
    detector_chebyshev m n q ε hm hn hq hq1 hε

end TongWorld.FiniteClock

