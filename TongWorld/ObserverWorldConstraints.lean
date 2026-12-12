import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace TongWorld.ObserverConstraints

/-!
# Physical Regularities from Observer Constraints (Foundational Verification)

This module machine-checks the load-bearing finite-space theorems, exact bridges,
and counterexamples for observer-conditioned configuration ensembles:
1. Finite-space KL conditioning identity `D_KL(Q ‖ μ) = -log μ(O)`, general Markov-kernel
   KL data-processing inequality, event Bernoulli KL pushforward, and finite-energy Gibbs
   separator screening `μ_S(s) ≥ exp(-|S|(log q + Λ))` and `D_KL(Q_S ‖ μ_S) ≤ |S|(log q + Λ)`.
2. Exact heterogeneous independent Bernoulli MGF factorization, log-concavity mean bound
   `∏_k (1 - p_k + p_k e^{-u}) ≤ (1 - p̄ + p̄ e^{-u})^N`, and exact Bernoulli KL Chernoff exponent.
3. Same-domain architecture counting on `(Fin c → Fin K) × (Fin r → Fin K → Bool)`:
   `K ≥ c` zero-error saturation, `≥ K^c` exact zero-error architectures on `T ≡ false`,
   exact bijection giving `K!` zero-error architectures on full-diversity `K`-type tables,
   protocol odds flip, and cancellation by normalized empirical-risk-minimizing calibration.
4. Finite rectangular step-kernel 2-step unsplit purification (`step_kernel_unsplit_purification`),
   reducing empirical optimization `F_{r,c}(V)` to finite type-simplex optimization.
5. High-mass `K`-ball covering bound (`≥ 1 - D / t`), non-transitivity of `≤ ε` distance,
   and small-mass unbounded-column-count tail counterexample.
6. Embedded realization-weight ratio bridge `Q_r(Lᶜ) ≤ (b / a) * μ(Lᶜ | C)`, log-oscillation
   posterior odds robustness bound, multi-slot existence saturation prior reversion,
   non-asymptotic Bayes held-out decomposition, and calibrated few-probe state identification.
7. Exchangeable random matrix counterexample (`permConj π A₀`) preserving realization spectra.
-/

/-- Finite-space Kullback–Leibler divergence `∑ ω, q ω * log (q ω / p ω)` on support of `q`. -/
noncomputable def finiteKL {Ω : Type*} [Fintype Ω] (q p : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, if q ω = 0 then 0 else q ω * Real.log (q ω / p ω)

/-- Conditional distribution `μ(· | O)` for an event `O : Finset Ω`. -/
noncomputable def condDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (O : Finset Ω) (ω : Ω) : ℝ :=
  if ω ∈ O then μ ω / (∑ v ∈ O, μ v) else 0

/-- 1. Exact Conditioning Budget Identity: `D_KL(μ(· | O) ‖ μ) = -log μ(O)`. -/
theorem conditioning_kl_eq_neg_log {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (O : Finset Ω)
    (hO_pos : 0 < ∑ v ∈ O, μ v) :
    finiteKL (condDist μ O) μ = -Real.log (∑ v ∈ O, μ v) := by
  set Z : ℝ := ∑ v ∈ O, μ v
  have hZ_ne : Z ≠ 0 := ne_of_gt hO_pos
  unfold finiteKL condDist
  have hterm : ∀ ω : Ω,
      (if (if ω ∈ O then μ ω / Z else 0) = 0 then 0
       else (if ω ∈ O then μ ω / Z else 0) * Real.log ((if ω ∈ O then μ ω / Z else 0) / μ ω)) =
      if ω ∈ O then (μ ω / Z) * (-Real.log Z) else 0 := by
    intro ω
    by_cases hω : ω ∈ O
    · simp only [hω, ↓reduceIte]
      by_cases hm0 : μ ω = 0
      · simp [hm0]
      · have hdiv0 : μ ω / Z ≠ 0 := div_ne_zero hm0 hZ_ne
        simp only [hdiv0, ↓reduceIte]
        have hratio : (μ ω / Z) / μ ω = Z⁻¹ := by
          field_simp [hm0, hZ_ne]
          ring
        rw [hratio, Real.log_inv]
    · simp [hω]
  rw [Finset.sum_congr rfl fun ω _ => hterm ω]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun ω => ω ∈ O) = O := by
    ext ω
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h⟩⟩
  rw [hfilt, ← Finset.sum_mul]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  change (Z * Z⁻¹) * (-Real.log Z) = -Real.log Z
  rw [mul_inv_cancel₀ hZ_ne, one_mul]

/-- Log-sum inequality on a finite index set: for `a_i ≥ 0` and `b_i > 0` with `∑ a_i > 0`,
    `(∑ a_i) * log ((∑ a_i) / (∑ b_i)) ≤ ∑ (if a_i = 0 then 0 else a_i * log (a_i / b_i))`. -/
theorem finite_log_sum_inequality {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 < b i)
    (hsum_a : 0 < ∑ i ∈ S, a i) :
    (∑ i ∈ S, a i) * Real.log ((∑ i ∈ S, a i) / (∑ i ∈ S, b i)) ≤
      ∑ i ∈ S, if a i = 0 then 0 else a i * Real.log (a i / b i) := by
  have hS_nonempty : S.Nonempty := Finset.nonempty_of_ne_empty (by
    intro hemp
    rw [hemp] at hsum_a
    norm_num at hsum_a)
  have hsum_b : 0 < ∑ i ∈ S, b i := Finset.sum_pos hb hS_nonempty
  set A := ∑ i ∈ S, a i
  set B := ∑ i ∈ S, b i
  have hpoint : ∀ i ∈ S,
      a i * Real.log (A / B) - (if a i = 0 then 0 else a i * Real.log (a i / b i)) ≤
      b i * (A / B) - a i := by
    intro i hi
    by_cases hai0 : a i = 0
    · simp only [hai0, ↓reduceIte, zero_mul, sub_zero]
      exact mul_nonneg (le_of_lt (hb i hi)) (div_nonneg (le_of_lt hsum_a) (le_of_lt hsum_b))
    · simp only [hai0, ↓reduceIte]
      have hai_pos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai0)
      have hbi_pos : 0 < b i := hb i hi
      have hratio_pos : 0 < (b i * (A / B)) / a i :=
        div_pos (mul_pos hbi_pos (div_pos hsum_a hsum_b)) hai_pos
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hai_pos)
      have hlog_eq : Real.log ((b i * (A / B)) / a i) = Real.log (A / B) - Real.log (a i / b i) := by
        have hrew : (b i * (A / B)) / a i = (A / B) / (a i / b i) := by
          field_simp [ne_of_gt hai_pos, ne_of_gt hbi_pos, ne_of_gt hsum_b]
          ring
        rw [hrew, Real.log_div (ne_of_gt (div_pos hsum_a hsum_b)) (ne_of_gt (div_pos hai_pos hbi_pos))]
      rw [hlog_eq] at hmul
      have hrhs : a i * ((b i * (A / B)) / a i - 1) = b i * (A / B) - a i := by
        field_simp [ne_of_gt hai_pos]
        ring
      linarith
  have hsum_le := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_le
  have hBA : B * (A / B) - A = 0 := by
    field_simp [ne_of_gt hsum_b]
  linarith

/-- Pushforward of a finite distribution `μ : X → ℝ` through a Markov kernel `K : X → Y → ℝ`. -/
noncomputable def pushMarkov {X Y : Type*} [Fintype X] (K : X → Y → ℝ) (μ : X → ℝ) (y : Y) : ℝ :=
  ∑ x : X, μ x * K x y

/-- 1B. General Markov-Kernel KL Data-Processing Inequality:
    For any strictly positive reference distribution `p : X → ℝ`, nonnegative `q : X → ℝ`,
    and row-normalized Markov kernel `K : X → Y → ℝ` (`K x y ≥ 0`, `∑ y, K x y = 1`),
    `D_KL(pushMarkov K q ‖ pushMarkov K p) ≤ D_KL(q ‖ p)`. -/
theorem finiteKL_pushMarkov_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (q p : X → ℝ) (K : X → Y → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 < p x)
    (hK_nonneg : ∀ x y, 0 ≤ K x y)
    (hK_norm : ∀ x, ∑ y : Y, K x y = 1) :
    finiteKL (pushMarkov K q) (pushMarkov K p) ≤ finiteKL q p := by
  unfold finiteKL pushMarkov
  have hcol : ∀ y : Y,
      (if (∑ x : X, q x * K x y) = 0 then 0
       else (∑ x : X, q x * K x y) * Real.log ((∑ x : X, q x * K x y) / (∑ x : X, p x * K x y))) ≤
      ∑ x : X, if q x = 0 then 0 else (q x * K x y) * Real.log (q x / p x) := by
    intro y
    by_cases hqy : (∑ x : X, q x * K x y) = 0
    · simp only [hqy, ↓reduceIte]
      have hterm0 : ∀ x : X, q x * K x y = 0 := by
        intro x
        have hnonneg : ∀ z ∈ (Finset.univ : Finset X), 0 ≤ q z * K z y :=
          fun z _ => mul_nonneg (hq z) (hK_nonneg z y)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hqy x (Finset.mem_univ x)
      refine Finset.sum_nonneg fun x _ => ?_
      by_cases hqx0 : q x = 0
      · simp [hqx0]
      · simp [hqx0, hterm0 x]
    · simp only [hqy, ↓reduceIte]
      have hqy_nonneg : 0 ≤ ∑ x : X, q x * K x y :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hq x) (hK_nonneg x y)
      have hqy_pos : 0 < ∑ x : X, q x * K x y := lt_of_le_of_ne hqy_nonneg (Ne.symm hqy)
      let S : Finset X := Finset.univ.filter (fun x => 0 < K x y)
      have hsum_qS : (∑ x : X, q x * K x y) = ∑ x ∈ S, q x * K x y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hpos : 0 < K x y
        · simp [hpos]
        · have h0 : K x y = 0 := le_antisymm (not_lt.mp hpos) (hK_nonneg x y)
          simp [hpos, h0]
      have hsum_pS : (∑ x : X, p x * K x y) = ∑ x ∈ S, p x * K x y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hpos : 0 < K x y
        · simp [hpos]
        · have h0 : K x y = 0 := le_antisymm (not_lt.mp hpos) (hK_nonneg x y)
          simp [hpos, h0]
      rw [hsum_qS, hsum_pS]
      have hlsi := finite_log_sum_inequality S (fun x => q x * K x y) (fun x => p x * K x y)
        (fun x _ => mul_nonneg (hq x) (hK_nonneg x y))
        (fun x hx => mul_pos (hp x) (Finset.mem_filter.mp hx).2)
        (by rwa [← hsum_qS])
      calc
        (∑ x ∈ S, q x * K x y) * Real.log ((∑ x ∈ S, q x * K x y) / (∑ x ∈ S, p x * K x y))
            ≤ ∑ x ∈ S, if q x * K x y = 0 then 0 else (q x * K x y) * Real.log ((q x * K x y) / (p x * K x y)) := hlsi
        _ = ∑ x : X, if q x = 0 then 0 else (q x * K x y) * Real.log (q x / p x) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hpos : 0 < K x y
              · simp only [hpos, ↓reduceIte]
                by_cases hqx0 : q x = 0
                · simp [hqx0]
                · have hprod0 : q x * K x y ≠ 0 := mul_ne_zero hqx0 (ne_of_gt hpos)
                  simp only [hqx0, hprod0, ↓reduceIte]
                  have hdiv_eq : (q x * K x y) / (p x * K x y) = q x / p x :=
                    mul_div_mul_right (q x) (p x) (ne_of_gt hpos)
                  rw [hdiv_eq]
              · have h0 : K x y = 0 := le_antisymm (not_lt.mp hpos) (hK_nonneg x y)
                simp [hpos, h0]
  calc
    ∑ y : Y, (if (∑ x : X, q x * K x y) = 0 then 0
              else (∑ x : X, q x * K x y) * Real.log ((∑ x : X, q x * K x y) / (∑ x : X, p x * K x y)))
        ≤ ∑ y : Y, ∑ x : X, if q x = 0 then 0 else (q x * K x y) * Real.log (q x / p x) :=
          Finset.sum_le_sum fun y _ => hcol y
    _ = ∑ x : X, ∑ y : Y, if q x = 0 then 0 else (q x * K x y) * Real.log (q x / p x) := Finset.sum_comm
    _ = ∑ x : X, if q x = 0 then 0 else q x * Real.log (q x / p x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hqx0 : q x = 0
          · simp [hqx0]
          · simp only [hqx0, ↓reduceIte]
            have hfactor : (∑ y : Y, (q x * K x y) * Real.log (q x / p x)) =
                q x * (∑ y : Y, K x y) * Real.log (q x / p x) := by
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [hfactor, hK_norm x, mul_one]

/-- Binary Shannon entropy in nats is bounded above by `log 2` for all `q ∈ [0, 1]`. -/
theorem binary_entropy_le_log_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (if q = 0 then 0 else -q * Real.log q) +
    (if 1 - q = 0 then 0 else -(1 - q) * Real.log (1 - q)) ≤ Real.log 2 := by
  by_cases h0 : q = 0
  · subst h0
    norm_num
    exact Real.log_nonneg (by norm_num)
  · by_cases h1 : q = 1
    · subst h1
      norm_num
      exact Real.log_nonneg (by norm_num)
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h0)
      have h1q_pos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 h1)
      have h1q_ne : 1 - q ≠ 0 := ne_of_gt h1q_pos
      simp only [h0, h1q_ne, ↓reduceIte]
      have ha : Real.log ((1 / 2 : ℝ) / q) ≤ (1 / 2 : ℝ) / q - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by norm_num) hq_pos)
      have hb : Real.log ((1 / 2 : ℝ) / (1 - q)) ≤ (1 / 2 : ℝ) / (1 - q) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by norm_num) h1q_pos)
      have hma := mul_le_mul_of_nonneg_left ha hq0
      have hmb := mul_le_mul_of_nonneg_left hb (le_of_lt h1q_pos)
      rw [Real.log_div (by norm_num) (ne_of_gt hq_pos)] at hma
      rw [Real.log_div (by norm_num) h1q_ne] at hmb
      have hr1 : q * ((1 / 2 : ℝ) / q - 1) = 1 / 2 - q := by field_simp [ne_of_gt hq_pos]; ring
      have hr2 : (1 - q) * ((1 / 2 : ℝ) / (1 - q) - 1) = 1 / 2 - (1 - q) := by field_simp [h1q_ne]; ring
      rw [hr1] at hma
      rw [hr2] at hmb
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [hloghalf] at hma hmb
      linarith

/-- Quantitative Conditioning-Budget Obstruction:
    if `q, p ∈ (0, 1)` satisfy the Bernoulli KL bound
    `q * log (q / p) + (1 - q) * log ((1 - q) / (1 - p)) ≤ D`,
    then `q ≤ (D + log 2) / (-log p)`. -/
theorem bernoulli_kl_implies_posterior_upper {q p D : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hkl : q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) ≤ D) :
    q ≤ (D + Real.log 2) / (-Real.log p) := by
  have h1q_pos : 0 < 1 - q := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hneg_log_p : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
  rw [le_div_iff₀ hneg_log_p]
  have hent := binary_entropy_le_log_two (le_of_lt hq0) (le_of_lt hq1)
  simp only [ne_of_gt hq0, ne_of_gt h1q_pos, ↓reduceIte] at hent
  rw [Real.log_div (ne_of_gt hq0) (ne_of_gt hp0),
      Real.log_div (ne_of_gt h1q_pos) (ne_of_gt h1p_pos)] at hkl
  have h1p_nonpos : Real.log (1 - p) ≤ 0 := Real.log_nonpos (le_of_lt h1p_pos) (by linarith)
  have hdrop : 0 ≤ -(1 - q) * Real.log (1 - p) := by nlinarith
  nlinarith

/-- 1C. Finite-Energy Gibbs Separator Lower Bound & Boundary KL Screen (P1-5):
    On a separator configuration space `S_cfg` of cardinality `Fintype.card S_cfg`
    (e.g., `q ^ |S|`), if changing the separator state from `s'` to `s` alters the
    total interaction energy by at most `E_osc` (for sitewise bounded oscillation `Λ`, `E_osc = |S| * Λ`),
    so `μ(x, s) ≥ exp(-E_osc) * μ(x, s')` for all bulk configurations `x : Bulk`, then:
    1. Every separator marginal satisfies `μ_S(s) ≥ exp(-E_osc) / Fintype.card S_cfg`.
    2. Every probability distribution `Q_S` on `S_cfg` satisfies
       `D_KL(Q_S ‖ μ_S) ≤ log (Fintype.card S_cfg) + E_osc` (`= |S| * (log q + Λ)`). -/
theorem gibbs_separator_marginal_lower_bound
    {Bulk S_cfg : Type*} [Fintype Bulk] [Fintype S_cfg] [Nonempty S_cfg]
    (μ : Bulk → S_cfg → ℝ) (E_osc : ℝ)
    (hsum : ∑ x : Bulk, ∑ s : S_cfg, μ x s = 1)
    (hosc : ∀ (x : Bulk) (s s' : S_cfg), Real.exp (-E_osc) * μ x s' ≤ μ x s)
    (s : S_cfg) :
    Real.exp (-E_osc) / (Fintype.card S_cfg : ℝ) ≤ ∑ x : Bulk, μ x s := by
  have hcard_pos : (0 : ℝ) < Fintype.card S_cfg := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos]
  have hpair : ∀ s' : S_cfg, Real.exp (-E_osc) * (∑ x : Bulk, μ x s') ≤ ∑ x : Bulk, μ x s := by
    intro s'
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hosc x s s'
  have hsum_s' := Finset.sum_le_sum (s := (Finset.univ : Finset S_cfg)) fun s' _ => hpair s'
  rw [← Finset.mul_sum, Finset.sum_comm, hsum, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_s'
  linarith

theorem gibbs_separator_kl_upper_bound
    {S_cfg : Type*} [Fintype S_cfg] [Nonempty S_cfg]
    (Q_S μ_S : S_cfg → ℝ) (E_osc : ℝ)
    (hQ_nonneg : ∀ s, 0 ≤ Q_S s)
    (hQ_sum : ∑ s : S_cfg, Q_S s = 1)
    (hμ_lower : ∀ s, Real.exp (-E_osc) / (Fintype.card S_cfg : ℝ) ≤ μ_S s) :
    finiteKL Q_S μ_S ≤ Real.log (Fintype.card S_cfg : ℝ) + E_osc := by
  unfold finiteKL
  have hcard_pos : (0 : ℝ) < Fintype.card S_cfg := Nat.cast_pos.mpr Fintype.card_pos
  have hmin_pos : 0 < Real.exp (-E_osc) / (Fintype.card S_cfg : ℝ) :=
    div_pos (Real.exp_pos _) hcard_pos
  have hterm : ∀ s : S_cfg,
      (if Q_S s = 0 then 0 else Q_S s * Real.log (Q_S s / μ_S s)) ≤
      Q_S s * (Real.log (Fintype.card S_cfg : ℝ) + E_osc) := by
    intro s
    by_cases h0 : Q_S s = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hQs_pos : 0 < Q_S s := lt_of_le_of_ne (hQ_nonneg s) (Ne.symm h0)
      have hQs_le_one : Q_S s ≤ 1 := by
        have hle := Finset.single_le_sum (f := Q_S) (fun z _ => hQ_nonneg z) (Finset.mem_univ s)
        linarith
      have hμs_pos : 0 < μ_S s := lt_of_lt_of_le hmin_pos (hμ_lower s)
      have hratio_le : Q_S s / μ_S s ≤ 1 / (Real.exp (-E_osc) / (Fintype.card S_cfg : ℝ)) := by
        calc
          Q_S s / μ_S s ≤ 1 / μ_S s := div_le_div_of_nonneg_right hQs_le_one (le_of_lt hμs_pos)
          _ ≤ 1 / (Real.exp (-E_osc) / (Fintype.card S_cfg : ℝ)) :=
                one_div_le_one_div_of_le hmin_pos (hμ_lower s)
      have hlog_le := Real.log_le_log (div_pos hQs_pos hμs_pos) hratio_le
      have hrhs_eq : Real.log (1 / (Real.exp (-E_osc) / (Fintype.card S_cfg : ℝ))) =
          Real.log (Fintype.card S_cfg : ℝ) + E_osc := by
        have hsimp : 1 / (Real.exp (-E_osc) / (Fintype.card S_cfg : ℝ)) =
            (Fintype.card S_cfg : ℝ) * Real.exp E_osc := by
          rw [Real.exp_neg]
          field_simp [ne_of_gt hcard_pos, ne_of_gt (Real.exp_pos E_osc)]
          ring
        rw [hsimp, Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt (Real.exp_pos E_osc)), Real.log_exp]
      rw [hrhs_eq] at hlog_le
      exact mul_le_mul_of_nonneg_left hlog_le (hQ_nonneg s)
  calc
    ∑ s : S_cfg, (if Q_S s = 0 then 0 else Q_S s * Real.log (Q_S s / μ_S s))
        ≤ ∑ s : S_cfg, Q_S s * (Real.log (Fintype.card S_cfg : ℝ) + E_osc) :=
          Finset.sum_le_sum fun s _ => hterm s
    _ = (∑ s : S_cfg, Q_S s) * (Real.log (Fintype.card S_cfg : ℝ) + E_osc) := by rw [← Finset.sum_mul]
    _ = Real.log (Fintype.card S_cfg : ℝ) + E_osc := by rw [hQ_sum, one_mul]

/-- 2A. Untouched-Environment Obstruction:
    under a factorized reference measure `μ(x, y) = μ_obs x * μ_hold y`, conditioning on ANY
    nonnegative observer weight `g : Ω_obs → ℝ` with positive expectation leaves the marginal
    posterior on `Ω_hold` identically equal to `μ_hold`. -/
theorem untouched_environment_posterior_invariance
    {Ω_obs Ω_hold : Type*} [Fintype Ω_obs] [Fintype Ω_hold]
    (μ_obs g : Ω_obs → ℝ) (μ_hold : Ω_hold → ℝ)
    (hsum_hold : ∑ y : Ω_hold, μ_hold y = 1)
    (hZ : ∑ x : Ω_obs, μ_obs x * g x ≠ 0) (y : Ω_hold) :
    (∑ x : Ω_obs, (μ_obs x * μ_hold y) * g x) /
      (∑ x : Ω_obs, ∑ y' : Ω_hold, (μ_obs x * μ_hold y') * g x) = μ_hold y := by
  have hnum : (∑ x : Ω_obs, (μ_obs x * μ_hold y) * g x) =
      μ_hold y * (∑ x : Ω_obs, μ_obs x * g x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hden : (∑ x : Ω_obs, ∑ y' : Ω_hold, (μ_obs x * μ_hold y') * g x) =
      ∑ x : Ω_obs, μ_obs x * g x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : (∑ y' : Ω_hold, (μ_obs x * μ_hold y') * g x) =
        (μ_obs x * g x) * ∑ y' : Ω_hold, μ_hold y' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => by ring
    rw [h1, hsum_hold, mul_one]
  rw [hnum, hden, mul_div_cancel_right₀ _ hZ]

/-- 2B. Screen Cancellation of Pure Internal Observer Complexity. -/
theorem screen_internal_rarity_cancels
    {Ω_obs Ω_hold : Type*} [Fintype Ω_obs] [Fintype Ω_hold]
    (μ_joint : Ω_obs → Ω_hold → ℝ) (h : Ω_obs → ℝ) (c_int : ℝ)
    (hc : c_int ≠ 0)
    (y : Ω_hold) :
    (∑ x : Ω_obs, μ_joint x y * (c_int * h x)) /
      (∑ x : Ω_obs, ∑ y' : Ω_hold, μ_joint x y' * (c_int * h x)) =
    (∑ x : Ω_obs, μ_joint x y * h x) /
      (∑ x : Ω_obs, ∑ y' : Ω_hold, μ_joint x y' * h x) := by
  have hnum : (∑ x : Ω_obs, μ_joint x y * (c_int * h x)) =
      c_int * ∑ x : Ω_obs, μ_joint x y * h x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hden : (∑ x : Ω_obs, ∑ y' : Ω_hold, μ_joint x y' * (c_int * h x)) =
      c_int * ∑ x : Ω_obs, ∑ y' : Ω_hold, μ_joint x y' * h x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- 2C. Screen External Selection Ratio Bound. -/
theorem screen_kl_le_neg_log_external_ratio
    {Ω_obs : Type*} [Fintype Ω_obs]
    (μ_obs g : Ω_obs → ℝ) (g_max : ℝ)
    (hμ_pos : ∀ x, 0 < μ_obs x)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_le : ∀ x, g x ≤ g_max)
    (hZ_pos : 0 < ∑ x : Ω_obs, μ_obs x * g x) :
    let Z := ∑ x : Ω_obs, μ_obs x * g x
    let Q := fun x => (μ_obs x * g x) / Z
    finiteKL Q μ_obs ≤ -Real.log (Z / g_max) := by
  intro Z Q
  have hgmax_pos : 0 < g_max := by
    by_contra hle
    push_neg at hle
    have h0 : ∑ x : Ω_obs, μ_obs x * g x ≤ 0 := by
      refine Finset.sum_nonpos fun x _ => ?_
      have hgx : g x = 0 := le_antisymm (le_trans (hg_le x) hle) (hg_nonneg x)
      simp [hgx]
    linarith
  unfold finiteKL
  have hbound : ∀ x : Ω_obs,
      (if Q x = 0 then 0 else Q x * Real.log (Q x / μ_obs x)) ≤
      Q x * (-Real.log (Z / g_max)) := by
    intro x
    by_cases hQx : Q x = 0
    · simp [hQx]
    · simp only [hQx, ↓reduceIte]
      have hQx_nonneg : 0 ≤ Q x := div_nonneg (mul_nonneg (le_of_lt (hμ_pos x)) (hg_nonneg x)) (le_of_lt hZ_pos)
      have hQx_pos : 0 < Q x := lt_of_le_of_ne hQx_nonneg (Ne.symm hQx)
      have hgx_pos : 0 < g x := by
        by_contra hgx0
        push_neg at hgx0
        have : g x = 0 := le_antisymm hgx0 (hg_nonneg x)
        have : Q x = 0 := by simp [Q, this]
        exact hQx this
      have hratio : Q x / μ_obs x = g x / Z := by
        dsimp [Q]
        field_simp [ne_of_gt (hμ_pos x), ne_of_gt hZ_pos]
        ring
      rw [hratio]
      have hlog_le : Real.log (g x / Z) ≤ -Real.log (Z / g_max) := by
        have h1 : g x / Z ≤ g_max / Z := div_le_div_of_nonneg_right (hg_le x) (le_of_lt hZ_pos)
        have h2 : Real.log (g x / Z) ≤ Real.log (g_max / Z) :=
          Real.log_le_log (div_pos hgx_pos hZ_pos) h1
        have h3 : Real.log (g_max / Z) = -Real.log (Z / g_max) := by
          rw [← Real.log_inv, inv_div]
        linarith
      exact mul_le_mul_of_nonneg_left hlog_le hQx_nonneg
  calc
    ∑ x : Ω_obs, (if Q x = 0 then 0 else Q x * Real.log (Q x / μ_obs x))
        ≤ ∑ x : Ω_obs, Q x * (-Real.log (Z / g_max)) := Finset.sum_le_sum fun x _ => hbound x
    _ = (∑ x : Ω_obs, Q x) * (-Real.log (Z / g_max)) := by rw [← Finset.sum_mul]
    _ = -Real.log (Z / g_max) := by
        have hQsum : ∑ x : Ω_obs, Q x = 1 := by
          dsimp [Q]
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
          exact mul_inv_cancel₀ (ne_of_gt hZ_pos)
        rw [hQsum, one_mul]

/-- 3. Representation-Multiplicity Invariance vs. Observer-Counting Distortion. -/
theorem existence_invariant_under_representation_duplication
    {W : Type*} (χ : W → Bool) (m : W → ℕ) (hm : ∀ w, 1 ≤ m w) (w : W) :
    (0 < m w * (if χ w then 1 else 0)) ↔ χ w = true := by
  cases h : χ w <;> simp [h]
  exact Nat.pos_of_ne_zero (by have := hm w; omega)

theorem count_weighting_flips_world_odds :
    let μ : Bool → ℝ := fun _ => 1 / 2
    let m : Bool → ℝ := fun b => if b then 1 else 4
    (μ true * 1) / (μ true * 1 + μ false * 1) = 1 / 2 ∧
    (μ true * m true) / (μ true * m true + μ false * m false) = 1 / 5 := by
  norm_num

/-- Capacity Saturation (`K ≥ c`, P0-4): whenever `c ≤ K`, EVERY binary table
    `T : Fin r → Fin c → Bool` admits an exact zero-error architecture `(s, g)`. -/
theorem capacity_ge_contexts_zero_error_saturation {r c K : ℕ} (hcK : c ≤ K)
    (T : Fin r → Fin c → Bool) :
    ∃ (s : Fin c → Fin K) (g : Fin r → Fin K → Bool), ∀ i j, g i (s j) = T i j := by
  refine ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hcK⟩,
          fun i k => if hk : k.1 < c then T i ⟨k.1, hk⟩ else false, ?_⟩
  intro i j
  simp [j.2]

/-- Frozen-World Wiring Multiplicity Theorem (fixed `g ≡ false` slice). -/
theorem frozen_world_admits_all_state_wirings (n_a n_c K_s : ℕ) :
    Fintype.card {s : Fin n_c → Fin K_s //
      ∀ (i : Fin n_a) (j : Fin n_c), (fun _ : Fin n_a => fun _ : Fin K_s => false) i (s j) = false} =
    K_s ^ n_c := by
  simp [Fintype.card_fun, Fintype.card_fin]

/-- Same-Domain Frozen-World Lower Bound (P0-2): on the FULL architecture domain
    `(Fin c → Fin K) × (Fin r → Fin K → Bool)`, `T ≡ false` admits at least `K ^ c`
    exact zero-error architectures `(s, g)`. -/
theorem frozen_world_full_domain_card_ge (r c K : ℕ) :
    K ^ c ≤ Fintype.card {h : (Fin c → Fin K) × (Fin r → Fin K → Bool) //
      ∀ (i : Fin r) (j : Fin c), h.2 i (h.1 j) = false} := by
  let emb : (Fin c → Fin K) ↪ {h : (Fin c → Fin K) × (Fin r → Fin K → Bool) //
      ∀ (i : Fin r) (j : Fin c), h.2 i (h.1 j) = false} :=
    { toFun := fun s => ⟨(s, fun _ _ => false), fun _ _ => rfl⟩
      inj' := fun s₁ s₂ h => by
        have h1 := congrArg Subtype.val h
        exact congrArg Prod.fst h1 }
  calc
    K ^ c = Fintype.card (Fin c → Fin K) := by simp [Fintype.card_fun, Fintype.card_fin]
    _ ≤ Fintype.card _ := Fintype.card_le_of_injective emb emb.inj'

/-- On a `K_s`-context core where all `K_s` columns are pairwise distinct, EVERY zero-error
    state map `s : Fin K_s → Fin K_s` is forced to be injective. -/
theorem full_diversity_forces_injective_state_map {n_a K_s : ℕ}
    (T : Fin n_a → Fin K_s → Bool)
    (hsep : ∀ j₁ j₂ : Fin K_s, j₁ ≠ j₂ → ∃ i : Fin n_a, T i j₁ ≠ T i j₂)
    (s : Fin K_s → Fin K_s) (g : Fin n_a → Fin K_s → Bool)
    (hexact : ∀ i j, g i (s j) = T i j) :
    Function.Injective s := by
  intro j₁ j₂ hs
  by_contra hne
  rcases hsep j₁ j₂ hne with ⟨i, hi⟩
  have h1 := hexact i j₁
  have h2 := hexact i j₂
  rw [hs] at h1
  exact hi (h1.symm.trans h2)

/-- Exact Same-Domain Full-Diversity Architecture Count (`= K!`, P0-2):
    On ANY `r × c` binary table `T` containing `K` pairwise distinct core columns `ι : Fin K → Fin c`
    such that every column `j : Fin c` equals core column `τ j : Fin K`, the total number of
    zero-error architectures `(s, g)` in the FULL space `(Fin c → Fin K) × (Fin r → Fin K → Bool)`
    is IDENTICALLY equal to `K!` (`Nat.factorial K`). -/
theorem full_diversity_full_domain_exact_card {r c K : ℕ}
    (T : Fin r → Fin c → Bool)
    (ι : Fin K → Fin c) (τ : Fin c → Fin K)
    (hsep : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∃ i : Fin r, T i (ι k₁) ≠ T i (ι k₂))
    (htype : ∀ (i : Fin r) (j : Fin c), T i j = T i (ι (τ j))) :
    Fintype.card {h : (Fin c → Fin K) × (Fin r → Fin K → Bool) //
      ∀ (i : Fin r) (j : Fin c), h.2 i (h.1 j) = T i j} = Nat.factorial K := by
  classical
  have hτι : ∀ k : Fin K, τ (ι k) = k := by
    intro k
    exact Classical.byContradiction fun hne => by
      rcases hsep (τ (ι k)) k hne with ⟨i, hi⟩
      exact hi (htype i (ι k)).symm
  let toArch : Equiv.Perm (Fin K) →
      {h : (Fin c → Fin K) × (Fin r → Fin K → Bool) // ∀ i j, h.2 i (h.1 j) = T i j} :=
    fun σ => ⟨(fun j => σ (τ j), fun i q => T i (ι (σ.symm q))), fun i j => by
      simp only [Equiv.symm_apply_apply]
      exact (htype i j).symm⟩
  have hbij : Function.Bijective toArch := by
    constructor
    · intro σ₁ σ₂ hEq
      have hs := congrArg (fun x => x.1.1) hEq
      ext k
      have hk : σ₁ (τ (ι k)) = σ₂ (τ (ι k)) := congrFun hs (ι k)
      rw [hτι k] at hk
      exact congrArg Fin.val hk
    · rintro ⟨⟨s, g⟩, hexact⟩
      have hexact' : ∀ (i : Fin r) (j : Fin c), g i (s j) = T i j := hexact
      have hinj : Function.Injective (fun k : Fin K => s (ι k)) :=
        full_diversity_forces_injective_state_map (fun i k => T i (ι k)) hsep
          (fun k => s (ι k)) g (fun i k => hexact' i (ι k))
      let σ : Equiv.Perm (Fin K) := Equiv.ofBijective (fun k => s (ι k))
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
      have hσ_app : ∀ k : Fin K, σ k = s (ι k) := fun _ => rfl
      refine ⟨σ, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · funext j
        have hsymm : σ.symm (s j) = τ j :=
          Classical.byContradiction fun hne => by
            rcases hsep (σ.symm (s j)) (τ j) hne with ⟨i, hi⟩
            have hq : s (ι (σ.symm (s j))) = s j := by
              rw [← hσ_app]
              exact σ.apply_symm_apply (s j)
            have h1 := hexact' i (ι (σ.symm (s j)))
            rw [hq] at h1
            have h2 := hexact' i j
            have h3 := htype i j
            exact hi (h1.symm.trans (h2.trans h3))
        have happ := congrArg σ hsymm
        simpa [toArch] using happ.symm
      · funext i q
        dsimp [toArch]
        have hq : s (ι (σ.symm q)) = q := by
          rw [← hσ_app]
          exact σ.apply_symm_apply q
        have h1 := hexact' i (ι (σ.symm q))
        rw [hq] at h1
        exact h1.symm
  rw [← Fintype.card_of_bijective hbij, Fintype.card_perm, Fintype.card_fin]

/-- 4A. Embedded-Observer Counterfactual Operational Survival Bound (General MGF form). -/
theorem embedded_counterfactual_survival_bound
    {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq Ω]
    (μ : Ω → ℝ) (err : H → Ω → ℝ) (t E_max R_quad : ℝ)
    (hμ : ∀ w, 0 ≤ μ w) (ht : 0 ≤ t)
    (hmgf : ∀ h : H, ∑ w : Ω, μ w * Real.exp (-(t * err h w)) ≤ Real.exp (-R_quad)) :
    (∑ w ∈ Finset.univ.filter (fun w => ∃ h : H, err h w ≤ E_max), μ w) ≤
      (Fintype.card H : ℝ) * Real.exp (t * E_max - R_quad) := by
  classical
  have hunion :
      (∑ w ∈ Finset.univ.filter (fun w => ∃ h : H, err h w ≤ E_max), μ w) ≤
      ∑ h : H, ∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w := by
    calc
      (∑ w ∈ Finset.univ.filter (fun w => ∃ h : H, err h w ≤ E_max), μ w)
          = ∑ w : Ω, if (∃ h : H, err h w ≤ E_max) then μ w else 0 := by
              rw [Finset.sum_filter]
      _ ≤ ∑ w : Ω, ∑ h : H, if err h w ≤ E_max then μ w else 0 := by
            refine Finset.sum_le_sum fun w _ => ?_
            by_cases hex : ∃ h : H, err h w ≤ E_max
            · simp only [hex, ↓reduceIte]
              rcases hex with ⟨h0, hh0⟩
              calc
                μ w = (if err h0 w ≤ E_max then μ w else 0) := by simp [hh0]
                _ ≤ ∑ h : H, if err h w ≤ E_max then μ w else 0 :=
                    Finset.single_le_sum (f := fun h : H => if err h w ≤ E_max then μ w else 0)
                      (fun h _ => by dsimp only; split_ifs <;> linarith [hμ w]) (Finset.mem_univ h0)
            · simp only [hex, ↓reduceIte]
              exact Finset.sum_nonneg fun h _ => by split_ifs <;> linarith [hμ w]
      _ = ∑ h : H, ∑ w : Ω, if err h w ≤ E_max then μ w else 0 := Finset.sum_comm
      _ = ∑ h : H, ∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w := by
            refine Finset.sum_congr rfl fun h _ => (Finset.sum_filter _ _).symm
  have hchernoff : ∀ h : H,
      (∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w) ≤
      Real.exp (t * E_max - R_quad) := by
    intro h
    have h1 :
        Real.exp (-(t * E_max)) * (∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w) ≤
        ∑ w : Ω, μ w * Real.exp (-(t * err h w)) := by
      calc
        Real.exp (-(t * E_max)) * (∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w)
            = ∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w * Real.exp (-(t * E_max)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => by ring
        _ ≤ ∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w * Real.exp (-(t * err h w)) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have herr : err h w ≤ E_max := (Finset.mem_filter.mp hw).2
              have hexp : Real.exp (-(t * E_max)) ≤ Real.exp (-(t * err h w)) :=
                Real.exp_le_exp.mpr (by nlinarith)
              exact mul_le_mul_of_nonneg_left hexp (hμ w)
        _ ≤ ∑ w : Ω, μ w * Real.exp (-(t * err h w)) :=
              Finset.sum_le_univ_sum_of_nonneg fun w => mul_nonneg (hμ w) (le_of_lt (Real.exp_pos _))
    have h2 := le_trans h1 (hmgf h)
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos (t * E_max)))
    have hlhs :
        Real.exp (t * E_max) * (Real.exp (-(t * E_max)) *
          ∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w) =
        ∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hrhs : Real.exp (t * E_max) * Real.exp (-R_quad) = Real.exp (t * E_max - R_quad) := by
      rw [← Real.exp_add]
      ring_nf
    linarith
  calc
    (∑ w ∈ Finset.univ.filter (fun w => ∃ h : H, err h w ≤ E_max), μ w)
        ≤ ∑ h : H, ∑ w ∈ Finset.univ.filter (fun w => err h w ≤ E_max), μ w := hunion
    _ ≤ ∑ _h : H, Real.exp (t * E_max - R_quad) := Finset.sum_le_sum fun h _ => hchernoff h
    _ = (Fintype.card H : ℝ) * Real.exp (t * E_max - R_quad) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- 4B. Exact Heterogeneous Independent Bernoulli MGF Factorization & Mean Bound Bridge:
    1. Under product Bernoulli measure `∏ i, (if ω i then p i else 1 - p i)` on `Fin N → Bool`,
       the exact MGF of `∑ i, (if ω i then 1 else 0)` equals `∏ i, ((1 - p i) + p i * exp (-u))`.
    2. By `x_i ≤ m * exp (x_i / m - 1)` around the arithmetic mean `m`, the heterogeneous product
       is bounded above by `((1 - p̄) + p̄ * exp (-u)) ^ |ι|`. -/
theorem heterogeneous_bernoulli_mgf_eq :
    ∀ (N : ℕ) (p : Fin N → ℝ) (u : ℝ),
      (∑ ω : Fin N → Bool,
        (∏ i : Fin N, if ω i then p i else 1 - p i) *
          Real.exp (-(u * ∑ i : Fin N, if ω i then (1 : ℝ) else 0))) =
        ∏ i : Fin N, ((1 - p i) + p i * Real.exp (-u))
  | 0, _, _ => by
      simp [Fintype.univ_ofSubsingleton (default : Fin 0 → Bool)]
  | N + 1, p, u => by
      have hprod : ∀ ω : Fin (N + 1) → Bool,
          (∏ i : Fin (N + 1), if ω i then p i else 1 - p i) *
            Real.exp (-(u * ∑ i : Fin (N + 1), if ω i then (1 : ℝ) else 0)) =
          ∏ i : Fin (N + 1), (if ω i then p i * Real.exp (-u) else 1 - p i) := by
        intro ω
        have hexp : Real.exp (-(u * ∑ i : Fin (N + 1), if ω i then (1 : ℝ) else 0)) =
            ∏ i : Fin (N + 1), Real.exp (if ω i then -u else 0) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases ω i <;> simp
        rw [hexp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        cases ω i <;> simp
      simp_rw [hprod]
      let e : (Bool × (Fin N → Bool)) ≃ (Fin (N + 1) → Bool) :=
        Fin.consEquiv (fun _ : Fin (N + 1) => Bool)
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hcons : ∀ (b : Bool) (ω' : Fin N → Bool),
          (∏ i : Fin (N + 1), if e (b, ω') i then p i * Real.exp (-u) else 1 - p i) =
          (if b then p 0 * Real.exp (-u) else 1 - p 0) *
            ∏ j : Fin N, (if ω' j then p j.succ * Real.exp (-u) else 1 - p j.succ) := by
        intro b ω'
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hcons, ← Finset.mul_sum]
      have hind := heterogeneous_bernoulli_mgf_eq N (fun j => p j.succ) u
      have hprod' : ∀ ω' : Fin N → Bool,
          (∏ j : Fin N, if ω' j then p j.succ * Real.exp (-u) else 1 - p j.succ) =
          (∏ j : Fin N, if ω' j then p j.succ else 1 - p j.succ) *
            Real.exp (-(u * ∑ j : Fin N, if ω' j then (1 : ℝ) else 0)) := by
        intro ω'
        have hexp' : Real.exp (-(u * ∑ j : Fin N, if ω' j then (1 : ℝ) else 0)) =
            ∏ j : Fin N, Real.exp (if ω' j then -u else 0) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases ω' j <;> simp
        rw [hexp', ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        cases ω' j <;> simp
      simp_rw [hprod']
      rw [hind, Fin.prod_univ_succ]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring

theorem heterogeneous_bernoulli_mgf_le_mean_pow
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ) (u : ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    let p_bar := (∑ i : ι, p i) / (Fintype.card ι : ℝ)
    (∏ i : ι, ((1 - p i) + p i * Real.exp (-u))) ≤
      ((1 - p_bar) + p_bar * Real.exp (-u)) ^ Fintype.card ι := by
  intro p_bar
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set x : ι → ℝ := fun i => (1 - p i) + p i * Real.exp (-u)
  set m : ℝ := (1 - p_bar) + p_bar * Real.exp (-u)
  have hx_nonneg : ∀ i, 0 ≤ x i := by
    intro i
    have hexp := le_of_lt (Real.exp_pos (-u))
    have h1 : 0 ≤ 1 - p i := sub_nonneg.mpr (hp1 i)
    exact add_nonneg h1 (mul_nonneg (hp0 i) hexp)
  have hpbar0 : 0 ≤ p_bar := div_nonneg (Finset.sum_nonneg fun i _ => hp0 i) (le_of_lt hN_pos)
  have hpbar1 : p_bar ≤ 1 := by
    dsimp [p_bar]
    rw [div_le_one hN_pos]
    calc
      ∑ i : ι, p i ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => hp1 i
      _ = (Fintype.card ι : ℝ) := by simp
  have hm_pos : 0 < m := by
    by_cases hpbar_eq : p_bar = 1
    · dsimp [m]
      rw [hpbar_eq]
      simpa using Real.exp_pos (-u)
    · have h1 : 0 < 1 - p_bar := sub_pos.mpr (lt_of_le_of_ne hpbar1 hpbar_eq)
      have h2 : 0 ≤ p_bar * Real.exp (-u) := mul_nonneg hpbar0 (le_of_lt (Real.exp_pos (-u)))
      dsimp [m]
      linarith
  have hstep : ∀ i : ι, x i ≤ m * Real.exp (x i / m - 1) := by
    intro i
    have hexp_bound : (x i / m - 1) + 1 ≤ Real.exp (x i / m - 1) := Real.add_one_le_exp _
    have hsimp : (x i / m - 1) + 1 = x i / m := by ring
    rw [hsimp, div_le_iff₀ hm_pos] at hexp_bound
    linarith
  have hsum_zero : ∑ i : ι, (x i / m - 1) = 0 := by
    have hsum_x : ∑ i : ι, x i = (Fintype.card ι : ℝ) * m := by
      dsimp [x, m, p_bar]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [ne_of_gt hN_pos]
    rw [Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum_x]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ne_of_gt hm_pos]
  calc
    ∏ i : ι, x i ≤ ∏ i : ι, (m * Real.exp (x i / m - 1)) :=
      Finset.prod_le_prod (fun i _ => hx_nonneg i) (fun i _ => hstep i)
    _ = (∏ _i : ι, m) * (∏ i : ι, Real.exp (x i / m - 1)) := Finset.prod_mul_distrib
    _ = m ^ Fintype.card ι * Real.exp (∑ i : ι, (x i / m - 1)) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    _ = m ^ Fintype.card ι := by rw [hsum_zero, Real.exp_zero, mul_one]

/-- Exact Bernoulli Chernoff Exponent Evaluation:
    For `0 < δ < η ≤ p_bar < 1`, setting `u = log ((η * (1 - δ)) / (δ * (1 - η))) > 0` yields
    `exp (u * N * δ) * ((1 - p_bar) + p_bar * exp (-u)) ^ N ≤
     exp (-N * (δ * log (δ / η) + (1 - δ) * log ((1 - δ) / (1 - η))))`. -/
theorem bernoulli_chernoff_kl_exponent
    (N : ℕ) {δ η p_bar : ℝ}
    (hδ0 : 0 < δ) (hδη : δ < η) (hηp : η ≤ p_bar) (hp1 : p_bar < 1) :
    let u := Real.log ((η * (1 - δ)) / (δ * (1 - η)))
    0 < u ∧
    Real.exp (u * (N : ℝ) * δ) * ((1 - p_bar) + p_bar * Real.exp (-u)) ^ N ≤
      Real.exp (-(N : ℝ) * (δ * Real.log (δ / η) + (1 - δ) * Real.log ((1 - δ) / (1 - η)))) := by
  intro u
  have h1η : 0 < 1 - η := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hη0 : 0 < η := lt_trans hδ0 hδη
  have hratio_gt : 1 < (η * (1 - δ)) / (δ * (1 - η)) := by
    rw [one_lt_div (mul_pos hδ0 h1η)]
    nlinarith
  have hu_pos : 0 < u := Real.log_pos hratio_gt
  refine ⟨hu_pos, ?_⟩
  have hexp_neg_u : Real.exp (-u) = (δ * (1 - η)) / (η * (1 - δ)) := by
    dsimp [u]
    rw [Real.exp_neg, Real.exp_log (lt_trans zero_lt_one hratio_gt), inv_div]
  have hexp_lt_one : Real.exp (-u) < 1 := by
    rw [hexp_neg_u, div_lt_one (mul_pos hη0 h1δ)]
    nlinarith
  have hmean_le : (1 - p_bar) + p_bar * Real.exp (-u) ≤ (1 - η) / (1 - δ) := by
    have hmon : (1 - p_bar) + p_bar * Real.exp (-u) ≤ (1 - η) + η * Real.exp (-u) := by nlinarith
    have heval : (1 - η) + η * Real.exp (-u) = (1 - η) / (1 - δ) := by
      rw [hexp_neg_u]
      field_simp [ne_of_gt hη0, ne_of_gt h1δ]
      ring
    linarith
  have hmean_nonneg : 0 ≤ (1 - p_bar) + p_bar * Real.exp (-u) := by
    have h1p : 0 ≤ 1 - p_bar := by linarith
    have hp0 : 0 ≤ p_bar := le_of_lt (lt_of_lt_of_le hη0 hηp)
    exact add_nonneg h1p (mul_nonneg hp0 (le_of_lt (Real.exp_pos _)))
  have hpow_le : ((1 - p_bar) + p_bar * Real.exp (-u)) ^ N ≤ ((1 - η) / (1 - δ)) ^ N :=
    pow_le_pow_left₀ hmean_nonneg hmean_le N
  have hpow_exp : ((1 - η) / (1 - δ)) ^ N = Real.exp ((N : ℝ) * Real.log ((1 - η) / (1 - δ))) := by
    rw [← Real.exp_log (div_pos h1η h1δ), ← Real.exp_nat_mul]
    rw [Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.exp_pos (u * (N : ℝ) * δ)))
  rw [hpow_exp, ← Real.exp_add] at hmul
  have hexponent_eq :
      u * (N : ℝ) * δ + (N : ℝ) * Real.log ((1 - η) / (1 - δ)) =
      -(N : ℝ) * (δ * Real.log (δ / η) + (1 - δ) * Real.log ((1 - δ) / (1 - η))) := by
    dsimp [u]
    have hrew1 : Real.log ((η * (1 - δ)) / (δ * (1 - η))) =
        -Real.log (δ / η) + Real.log ((1 - δ) / (1 - η)) := by
      have hsplit : (η * (1 - δ)) / (δ * (1 - η)) = (η / δ) * ((1 - δ) / (1 - η)) := by
        field_simp [ne_of_gt hδ0, ne_of_gt h1η]
      rw [hsplit, Real.log_mul (ne_of_gt (div_pos hη0 hδ0)) (ne_of_gt (div_pos h1δ h1η))]
      have hinv : Real.log (η / δ) = -Real.log (δ / η) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
    have hrew2 : Real.log ((1 - η) / (1 - δ)) = -Real.log ((1 - δ) / (1 - η)) := by
      rw [← Real.log_inv, inv_div]
    rw [hrew1, hrew2]
    ring
  rw [hexponent_eq] at hmul
  exact hmul

/-- Exact cardinality of embedded `K_s`-state observer architectures on `n_a × n_c` tables. -/
theorem observer_architecture_card (n_a n_c K_s : ℕ) :
    Fintype.card ((Fin n_c → Fin K_s) × (Fin n_a → Fin K_s → Bool)) =
      K_s ^ n_c * 2 ^ (n_a * K_s) := by
  simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_mul, mul_comm n_a K_s]

/-- 5. Finite Rectangular Step-Kernel 2-Step Unsplit Purification (P0-7):
    For any `P × Q` step kernel `V : Fin P → Fin Q → ℝ`, any row/column type samples
    `u : Fin r → Fin P`, `v : Fin c → Fin Q`, and ANY split architecture
    `(s : Fin c → Fin K, g : Fin r → Fin K → Bool)` (`K ≥ 1`), there exists an UNSPLIT
    type-level architecture `(π₀ : Fin Q → Fin K, G₀ : Fin P → Fin K → Bool)` whose induced
    `(j ↦ π₀ (v j), (i, k) ↦ G₀ (u i) k)` achieves less-than-or-equal `L¹` error! -/
theorem step_kernel_unsplit_purification
    {P Q r c K : ℕ} [NeZero K]
    (V : Fin P → Fin Q → ℝ)
    (u : Fin r → Fin P) (v : Fin c → Fin Q)
    (s : Fin c → Fin K) (g : Fin r → Fin K → Bool) :
    ∃ (π₀ : Fin Q → Fin K) (G₀ : Fin P → Fin K → Bool),
      (∑ i : Fin r, ∑ j : Fin c,
        |V (u i) (v j) - if G₀ (u i) (π₀ (v j)) then (1 : ℝ) else 0|) ≤
      (∑ i : Fin r, ∑ j : Fin c,
        |V (u i) (v j) - if g i (s j) then (1 : ℝ) else 0|) := by
  classical
  let rowCost (a : Fin P) (k : Fin K) (bit : Bool) : ℝ :=
    ∑ j : Fin c, if s j = k then |V a (v j) - if bit then (1 : ℝ) else 0| else 0
  let G₀ : Fin P → Fin K → Bool := fun a k =>
    if rowCost a k true ≤ rowCost a k false then true else false
  have hG₀_opt : ∀ (a : Fin P) (k : Fin K) (bit : Bool), rowCost a k (G₀ a k) ≤ rowCost a k bit := by
    intro a k bit
    dsimp [G₀]
    split_ifs with hle
    · cases bit
      · exact hle
      · exact le_rfl
    · push_neg at hle
      cases bit
      · exact le_rfl
      · exact le_of_lt hle
  have hstepA :
      (∑ i : Fin r, ∑ j : Fin c, |V (u i) (v j) - if G₀ (u i) (s j) then (1 : ℝ) else 0|) ≤
      (∑ i : Fin r, ∑ j : Fin c, |V (u i) (v j) - if g i (s j) then (1 : ℝ) else 0|) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hpart : ∀ f : Fin K → Bool,
        (∑ j : Fin c, |V (u i) (v j) - if f (s j) then (1 : ℝ) else 0|) =
        ∑ k : Fin K, rowCost (u i) k (f k) := by
      intro f
      dsimp [rowCost]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [hpart (G₀ (u i)), hpart (g i)]
    exact Finset.sum_le_sum fun k _ => hG₀_opt (u i) k (g i k)
  let colCost (b : Fin Q) (k : Fin K) : ℝ :=
    ∑ i : Fin r, |V (u i) b - if G₀ (u i) k then (1 : ℝ) else 0|
  have hK_nonempty : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty
  have hex_min : ∀ b : Fin Q, ∃ k₀ : Fin K, ∀ k : Fin K, colCost b k₀ ≤ colCost b k := by
    intro b
    rcases Finset.exists_min_image Finset.univ (colCost b) hK_nonempty with ⟨k₀, _, hk₀⟩
    exact ⟨k₀, fun k => hk₀ k (Finset.mem_univ k)⟩
  choose π₀ hπ₀ using hex_min
  refine ⟨π₀, G₀, ?_⟩
  have hstepB :
      (∑ i : Fin r, ∑ j : Fin c, |V (u i) (v j) - if G₀ (u i) (π₀ (v j)) then (1 : ℝ) else 0|) ≤
      (∑ i : Fin r, ∑ j : Fin c, |V (u i) (v j) - if G₀ (u i) (s j) then (1 : ℝ) else 0|) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
    exact Finset.sum_le_sum fun j _ => hπ₀ (v j) (s j)
  exact le_trans hstepB hstepA

/-- 6. High-Mass `K`-Ball Covering Bound & Non-Transitivity / Complex-Tail Counterexamples (P0-10). -/
theorem distortion_implies_high_mass_ball_cover
    {c : ℕ} (w d : Fin c → ℝ) (D t : ℝ)
    (hw_nonneg : ∀ j, 0 ≤ w j)
    (hw_sum : ∑ j : Fin c, w j = 1)
    (hd_nonneg : ∀ j, 0 ≤ d j)
    (hD : ∑ j : Fin c, w j * d j ≤ D)
    (ht : 0 < t) :
    1 - D / t ≤ ∑ j ∈ Finset.univ.filter (fun j => d j ≤ t), w j := by
  let good := Finset.univ.filter (fun j : Fin c => d j ≤ t)
  let bad := Finset.univ.filter (fun j : Fin c => ¬(d j ≤ t))
  have hsplit : (∑ j ∈ good, w j) + (∑ j ∈ bad, w j) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hw_sum]
  have hbad_bound : t * (∑ j ∈ bad, w j) ≤ D := by
    calc
      t * (∑ j ∈ bad, w j) = ∑ j ∈ bad, w j * t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ bad, w j * d j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hgt : t < d j := not_le.mp (Finset.mem_filter.mp hj).2
            exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (hw_nonneg j)
      _ ≤ ∑ j : Fin c, w j * d j :=
            Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (hw_nonneg j) (hd_nonneg j)
      _ ≤ D := hD
  have hbad_div : (∑ j ∈ bad, w j) ≤ D / t := by
    rw [le_div_iff₀ ht]
    linarith
  linarith

theorem approx_indistinguishability_not_transitive :
    ∃ (col₀ col₁ col₂ : Fin 2 → ℝ),
      ((∑ i : Fin 2, |col₀ i - col₁ i|) / 2 ≤ (1 / 2 : ℝ)) ∧
      ((∑ i : Fin 2, |col₁ i - col₂ i|) / 2 ≤ (1 / 2 : ℝ)) ∧
      ¬((∑ i : Fin 2, |col₀ i - col₂ i|) / 2 ≤ (1 / 2 : ℝ)) := by
  refine ⟨![0, 0], ![0, 1], ![1, 1], ?_⟩
  simp [Fin.sum_univ_two]
  norm_num

theorem low_average_distortion_unbounded_distinct_columns (M : ℕ) (hM : 1 ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (T : Fin M → Fin (M + 1) → Bool) (w : Fin (M + 1) → ℝ),
      (∀ j, 0 < w j) ∧
      (∑ j : Fin (M + 1), w j = 1) ∧
      Function.Injective (fun j : Fin (M + 1) => fun i : Fin M => T i j) ∧
      (∑ j : Fin (M + 1), w j * ((∑ i : Fin M, if T i j then (1 : ℝ) else 0) / (M : ℝ))) ≤ ε := by
  let T : Fin M → Fin (M + 1) → Bool := fun i j => decide (j.1 = i.1 + 1)
  let w : Fin (M + 1) → ℝ := fun j => if j.1 = 0 then 1 - ε else ε / (M : ℝ)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  refine ⟨T, w, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp [w]
    split_ifs
    · linarith
    · exact div_pos hε0 hM_pos
  · rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin M, w i.succ) = ∑ _i : Fin M, (ε / (M : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [w, Nat.succ_ne_zero]
    have hw0 : w 0 = 1 - ε := rfl
    rw [hw0, htail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hM_pos]
  · intro j₁ j₂ hEq
    by_cases h1 : j₁.1 = 0
    · by_cases h2 : j₂.1 = 0
      · exact Fin.ext (h1.trans h2.symm)
      · have hk2 : j₂.1 - 1 < M := by omega
        have hrow := congrFun hEq ⟨j₂.1 - 1, hk2⟩
        dsimp [T] at hrow
        have hfalse : decide (j₁.1 = j₂.1 - 1 + 1) = false := by
          simp [h1]
        have htrue : decide (j₂.1 = j₂.1 - 1 + 1) = true := by
          simp; omega
        rw [hfalse, htrue] at hrow
        exact False.elim (Bool.false_ne_true hrow)
    · have hk1 : j₁.1 - 1 < M := by omega
      have hrow := congrFun hEq ⟨j₁.1 - 1, hk1⟩
      dsimp [T] at hrow
      have htrue : decide (j₁.1 = j₁.1 - 1 + 1) = true := by
        simp; omega
      rw [htrue] at hrow
      have hj2 : j₂.1 = j₁.1 - 1 + 1 := of_decide_eq_true hrow.symm
      exact Fin.ext (by omega)
  · have hcol_bound : ∀ j : Fin (M + 1),
        (∑ i : Fin M, if T i j then (1 : ℝ) else 0) / (M : ℝ) ≤ if j.1 = 0 then 0 else 1 := by
      intro j
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        have h0 : ∀ i : Fin M, T i j = false := by
          intro i
          dsimp [T]
          simp [hj0]
        simp [h0]
      · simp only [hj0, ↓reduceIte]
        rw [div_le_one hM_pos]
        calc
          (∑ i : Fin M, if T i j then (1 : ℝ) else 0) ≤ ∑ _i : Fin M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs <;> norm_num
          _ = (M : ℝ) := by simp
    calc
      (∑ j : Fin (M + 1), w j * ((∑ i : Fin M, if T i j then (1 : ℝ) else 0) / (M : ℝ)))
          ≤ ∑ j : Fin (M + 1), w j * (if j.1 = 0 then 0 else 1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hw_pos : 0 ≤ w j := by
              dsimp [w]
              split_ifs
              · linarith
              · exact le_of_lt (div_pos hε0 hM_pos)
            exact mul_le_mul_of_nonneg_left (hcol_bound j) hw_pos
      _ = ε := by
            rw [Fin.sum_univ_succ]
            have htail : (∑ i : Fin M, w i.succ * (if (i.succ).1 = 0 then (0 : ℝ) else 1)) =
                ∑ _i : Fin M, (ε / (M : ℝ)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [w, Nat.succ_ne_zero]
            rw [htail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [Fin.val_zero, ↓reduceIte, mul_zero, zero_add]
            field_simp [ne_of_gt hM_pos]

/-- 7. Exchangeable Random Matrix Counterexample (`permConj π A₀`). -/
def permConj {n : ℕ} (π : Equiv.Perm (Fin n)) (A₀ : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  A₀ (π i) (π j)

theorem permConj_preserves_eigenvector {n : ℕ} (π : Equiv.Perm (Fin n))
    (A₀ : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (lam : ℝ)
    (heig : ∀ i : Fin n, ∑ j : Fin n, A₀ i j * v j = lam * v i) (i : Fin n) :
    ∑ j : Fin n, permConj π A₀ i j * v (π j) = lam * v (π i) := by
  unfold permConj
  have hbij : (∑ j : Fin n, A₀ (π i) (π j) * v (π j)) = ∑ k : Fin n, A₀ (π i) k * v k :=
    Equiv.sum_comp π (fun k => A₀ (π i) k * v k)
  rw [hbij, heig (π i)]

theorem uniform_permConj_distribution_exchangeable {n : ℕ}
    (A₀ : Fin n → Fin n → ℝ) (Φ : (Fin n → Fin n → ℝ) → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ π : Equiv.Perm (Fin n), Φ (fun i j => permConj π A₀ (σ i) (σ j))) =
      ∑ π : Equiv.Perm (Fin n), Φ (permConj π A₀) := by
  have hcomp : ∀ π : Equiv.Perm (Fin n),
      (fun i j => permConj π A₀ (σ i) (σ j)) = permConj (π * σ) A₀ := by
    intro π
    funext i j
    rfl
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun π => Φ (permConj π A₀))

/-- 8. Calibrated Sensory Acquisition Cancels Frozen-World Wiring Degeneracy. -/
theorem calibrated_acquisition_cancels_wiring_degeneracy
    {Ω H : Type*} [Fintype H]
    (K : Ω → H → ℝ) (err : H → Ω → ℝ) (δ : ℝ) (w : Ω)
    (hnorm : ∑ h : H, K w h = 1)
    (hopt : ∀ h : H, K w h ≠ 0 → ∀ h' : H, err h w ≤ err h' w) :
    (∑ h : H, K w h * (if err h w ≤ δ then (1 : ℝ) else 0)) =
      if (∃ h' : H, err h' w ≤ δ) then 1 else 0 := by
  classical
  by_cases hex : ∃ h' : H, err h' w ≤ δ
  · simp only [hex, ↓reduceIte]
    rcases hex with ⟨h0, hh0⟩
    have hterm : ∀ h : H, K w h * (if err h w ≤ δ then (1 : ℝ) else 0) = K w h := by
      intro h
      by_cases hK : K w h = 0
      · simp [hK]
      · have hle : err h w ≤ δ := le_trans (hopt h hK h0) hh0
        simp [hle]
    rw [Finset.sum_congr rfl fun h _ => hterm h]
    exact hnorm
  · simp only [hex, ↓reduceIte]
    push_neg at hex
    have hterm : ∀ h : H, K w h * (if err h w ≤ δ then (1 : ℝ) else 0) = 0 := by
      intro h
      have hgt : ¬(err h w ≤ δ) := not_le.mpr (hex h)
      simp [hgt]
    rw [Finset.sum_congr rfl fun h _ => hterm h]
    simp

/-- 9A. Embedded Realization-Weight Posterior Bridge (P0-3):
    If `r(ω) = 0` outside compatibility set `C` and `0 < a ≤ r(ω) ≤ b` on `C`, then
    the embedded posterior failure `Q_r(Lᶜ)` is bounded by `(b / a) * μ(Lᶜ | C)`. -/
theorem realization_weight_posterior_bridge
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ r : Ω → ℝ) (C L : Finset Ω) (a b : ℝ)
    (hμ_nonneg : ∀ ω, 0 ≤ μ ω)
    (ha_pos : 0 < a)
    (hr_out : ∀ ω, ω ∉ C → r ω = 0)
    (hr_in : ∀ ω ∈ C, a ≤ r ω ∧ r ω ≤ b)
    (hC_pos : 0 < ∑ ω ∈ C, μ ω) :
    (∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ L), μ ω * r ω) /
      (∑ ω : Ω, μ ω * r ω) ≤
      (b / a) * ((∑ ω ∈ C.filter (fun ω => ω ∉ L), μ ω) / (∑ ω ∈ C, μ ω)) := by
  have hden_eq : (∑ ω : Ω, μ ω * r ω) = ∑ ω ∈ C, μ ω * r ω := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun ω => ω ∈ C)]
    have hfiltC : Finset.univ.filter (fun ω => ω ∈ C) = C := by
      ext ω; simp
    have hout0 : ∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ C), μ ω * r ω = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      rw [hr_out ω (Finset.mem_filter.mp hω).2, mul_zero]
    rw [hfiltC, hout0, add_zero]
  have hden_ge : a * (∑ ω ∈ C, μ ω) ≤ ∑ ω : Ω, μ ω * r ω := by
    rw [hden_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have h1 := mul_le_mul_of_nonneg_left (hr_in ω hω).1 (hμ_nonneg ω)
    linarith
  have hden_pos : 0 < ∑ ω : Ω, μ ω * r ω := lt_of_lt_of_le (mul_pos ha_pos hC_pos) hden_ge
  have hnum_eq : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ L), μ ω * r ω) =
      ∑ ω ∈ C.filter (fun ω => ω ∉ L), μ ω * r ω := by
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun ω => ω ∈ C)]
    have hfiltC : Finset.univ.filter (fun ω => ω ∈ C) = C := by
      ext ω; simp
    have hout0 : ∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ C), (if ω ∉ L then μ ω * r ω else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      rw [hr_out ω (Finset.mem_filter.mp hω).2, mul_zero, ite_self]
    rw [hfiltC, hout0, add_zero]
  have hnum_le : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ L), μ ω * r ω) ≤
      b * (∑ ω ∈ C.filter (fun ω => ω ∉ L), μ ω) := by
    rw [hnum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have hC := (Finset.mem_filter.mp hω).1
    have h1 := mul_le_mul_of_nonneg_left (hr_in ω hC).2 (hμ_nonneg ω)
    linarith
  have hnum_nonneg : 0 ≤ b * (∑ ω ∈ C.filter (fun ω => ω ∉ L), μ ω) := by
    refine le_trans ?_ hnum_le
    refine Finset.sum_nonneg fun ω _ => ?_
    by_cases hC : ω ∈ C
    · exact mul_nonneg (hμ_nonneg ω) (le_trans (le_of_lt ha_pos) (hr_in ω hC).1)
    · rw [hr_out ω hC, mul_zero]
  calc
    (∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ L), μ ω * r ω) / (∑ ω : Ω, μ ω * r ω)
        ≤ (b * ∑ ω ∈ C.filter (fun ω => ω ∉ L), μ ω) / (∑ ω : Ω, μ ω * r ω) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
    _ ≤ (b * ∑ ω ∈ C.filter (fun ω => ω ∉ L), μ ω) / (a * ∑ ω ∈ C, μ ω) :=
          div_le_div_of_nonneg_left hnum_nonneg (mul_pos ha_pos hC_pos) hden_ge
    _ = (b / a) * ((∑ ω ∈ C.filter (fun ω => ω ∉ L), μ ω) / (∑ ω ∈ C, μ ω)) := by
          field_simp [ne_of_gt ha_pos, ne_of_gt hC_pos]

/-- 9B. Reweighted Posterior Odds Log-Oscillation Robustness Bound (P1-4):
    If `exp m_min ≤ f ω ≤ exp m_max` across bad/good events `B, G`, the reweighted bad-to-good
    odds shift by at most `exp (m_max - m_min)`. -/
theorem reweighted_posterior_odds_oscillation_bound
    {Ω : Type*} (Q f : Ω → ℝ) (B G : Finset Ω) (m_min m_max : ℝ)
    (hQ_nonneg : ∀ ω, 0 ≤ Q ω)
    (hf_upper : ∀ ω ∈ B, f ω ≤ Real.exp m_max)
    (hf_lower : ∀ ω ∈ G, Real.exp m_min ≤ f ω)
    (hG_pos : 0 < ∑ ω ∈ G, Q ω) :
    (∑ ω ∈ B, Q ω * f ω) / (∑ ω ∈ G, Q ω * f ω) ≤
      Real.exp (m_max - m_min) * ((∑ ω ∈ B, Q ω) / (∑ ω ∈ G, Q ω)) := by
  have hnum : (∑ ω ∈ B, Q ω * f ω) ≤ Real.exp m_max * (∑ ω ∈ B, Q ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have h1 := mul_le_mul_of_nonneg_left (hf_upper ω hω) (hQ_nonneg ω)
    linarith
  have hden : Real.exp m_min * (∑ ω ∈ G, Q ω) ≤ ∑ ω ∈ G, Q ω * f ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have h1 := mul_le_mul_of_nonneg_left (hf_lower ω hω) (hQ_nonneg ω)
    linarith
  have hden_low_pos : 0 < Real.exp m_min * (∑ ω ∈ G, Q ω) :=
    mul_pos (Real.exp_pos m_min) hG_pos
  have hden_pos : 0 < ∑ ω ∈ G, Q ω * f ω := lt_of_lt_of_le hden_low_pos hden
  have hnum_nonneg : 0 ≤ Real.exp m_max * (∑ ω ∈ B, Q ω) :=
    mul_nonneg (le_of_lt (Real.exp_pos m_max)) (Finset.sum_nonneg fun ω _ => hQ_nonneg ω)
  calc
    (∑ ω ∈ B, Q ω * f ω) / (∑ ω ∈ G, Q ω * f ω)
        ≤ (Real.exp m_max * ∑ ω ∈ B, Q ω) / (∑ ω ∈ G, Q ω * f ω) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
    _ ≤ (Real.exp m_max * ∑ ω ∈ B, Q ω) / (Real.exp m_min * ∑ ω ∈ G, Q ω) :=
          div_le_div_of_nonneg_left hnum_nonneg hden_low_pos hden
    _ = Real.exp (m_max - m_min) * ((∑ ω ∈ B, Q ω) / (∑ ω ∈ G, Q ω)) := by
          rw [Real.exp_sub]
          field_simp [ne_of_gt (Real.exp_pos m_min), ne_of_gt hG_pos]

/-- 9C. Multi-Slot Existence Saturation Reverts to Prior (P0-9):
    When all classes `j` have independent-slot survival `ℓ_j = 1 - (1 - p_j)^M ∈ [1 - η, 1]`
    (`η < 1`), the posterior `Q(i) = π_i ℓ_i / ∑_j π_j ℓ_j` is trapped inside
    `[(1 - η) * π_i, π_i / (1 - η)]`, reverting to the prior `π_i` as `η → 0`. -/
theorem multiplicity_saturation_reverts_to_prior
    {C : Type*} [Fintype C]
    (π p : C → ℝ) (M : ℕ) (η : ℝ)
    (hπ_nonneg : ∀ j, 0 ≤ π j)
    (hπ_sum : ∑ j : C, π j = 1)
    (hp1 : ∀ j, p j ≤ 1)
    (hη1 : η < 1)
    (hsat : ∀ j, (1 - p j) ^ M ≤ η)
    (i : C) :
    let ℓ := fun j => 1 - (1 - p j) ^ M
    let Z := ∑ j : C, π j * ℓ j
    (1 - η) * π i ≤ (π i * ℓ i) / Z ∧ (π i * ℓ i) / Z ≤ π i / (1 - η) := by
  intro ℓ Z
  have h1η_pos : 0 < 1 - η := by linarith
  have hℓ_low : ∀ j, 1 - η ≤ ℓ j := fun j => by dsimp [ℓ]; linarith [hsat j]
  have hℓ_high : ∀ j, ℓ j ≤ 1 := by
    intro j
    dsimp [ℓ]
    have hpow_nonneg : 0 ≤ (1 - p j) ^ M := pow_nonneg (sub_nonneg.mpr (hp1 j)) M
    linarith
  have hZ_low : 1 - η ≤ Z := by
    calc
      1 - η = (∑ j : C, π j) * (1 - η) := by rw [hπ_sum, one_mul]
      _ = ∑ j : C, π j * (1 - η) := Finset.sum_mul _ _ _
      _ ≤ ∑ j : C, π j * ℓ j := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hℓ_low j) (hπ_nonneg j)
  have hZ_high : Z ≤ 1 := by
    calc
      ∑ j : C, π j * ℓ j ≤ ∑ j : C, π j * 1 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hℓ_high j) (hπ_nonneg j)
      _ = 1 := by simp [hπ_sum]
  have hZ_pos : 0 < Z := lt_of_lt_of_le h1η_pos hZ_low
  constructor
  · rw [le_div_iff₀ hZ_pos]
    have h1 : (1 - η) * π i * Z ≤ (1 - η) * π i * 1 :=
      mul_le_mul_of_nonneg_left hZ_high (mul_nonneg (le_of_lt h1η_pos) (hπ_nonneg i))
    have h2 : π i * (1 - η) ≤ π i * ℓ i := mul_le_mul_of_nonneg_left (hℓ_low i) (hπ_nonneg i)
    linarith
  · calc
      (π i * ℓ i) / Z ≤ (π i * 1) / Z :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hℓ_high i) (hπ_nonneg i)) (le_of_lt hZ_pos)
      _ = π i / Z := by rw [mul_one]
      _ ≤ π i / (1 - η) := div_le_div_of_nonneg_left (hπ_nonneg i) h1η_pos hZ_low

/-- 10. Unconditional Non-Asymptotic Bayes Held-Out Decomposition Bound. -/
theorem nonasymptotic_bayes_heldout_bound
    {W : Type*} [Fintype W] [DecidableEq W]
    (π p_obs p_fail : W → ℝ) (good : Finset W) (ε_hold η_bad : ℝ)
    (hπ_nonneg : ∀ w, 0 ≤ π w) (hπ_sum : ∑ w : W, π w ≤ 1)
    (hobs_nonneg : ∀ w, 0 ≤ p_obs w)
    (hfail_le_one : ∀ w, p_fail w ≤ 1)
    (hgood : ∀ w ∈ good, p_fail w ≤ ε_hold)
    (hbad : ∀ w, w ∉ good → p_obs w ≤ η_bad)
    (hε_nonneg : 0 ≤ ε_hold) (hη_nonneg : 0 ≤ η_bad)
    (hZ_pos : 0 < ∑ w : W, π w * p_obs w) :
    (∑ w : W, π w * p_obs w * p_fail w) / (∑ w : W, π w * p_obs w) ≤
      ε_hold + η_bad / (∑ w : W, π w * p_obs w) := by
  set Z := ∑ w : W, π w * p_obs w
  have hpoint : ∀ w : W, π w * p_obs w * p_fail w ≤
      ε_hold * (π w * p_obs w) + (if w ∈ good then 0 else π w * η_bad) := by
    intro w
    by_cases hw : w ∈ good
    · simp only [hw, ↓reduceIte, add_zero]
      have h1 : π w * p_obs w * p_fail w ≤ π w * p_obs w * ε_hold :=
        mul_le_mul_of_nonneg_left (hgood w hw) (mul_nonneg (hπ_nonneg w) (hobs_nonneg w))
      linarith
    · simp only [hw, ↓reduceIte]
      have h1 : π w * p_obs w * p_fail w ≤ π w * p_obs w * 1 :=
        mul_le_mul_of_nonneg_left (hfail_le_one w) (mul_nonneg (hπ_nonneg w) (hobs_nonneg w))
      have h2 : π w * p_obs w ≤ π w * η_bad :=
        mul_le_mul_of_nonneg_left (hbad w hw) (hπ_nonneg w)
      have h3 : 0 ≤ ε_hold * (π w * p_obs w) :=
        mul_nonneg hε_nonneg (mul_nonneg (hπ_nonneg w) (hobs_nonneg w))
      linarith
  have hsum : (∑ w : W, π w * p_obs w * p_fail w) ≤ ε_hold * Z + η_bad := by
    calc
      ∑ w : W, π w * p_obs w * p_fail w
          ≤ ∑ w : W, (ε_hold * (π w * p_obs w) + (if w ∈ good then 0 else π w * η_bad)) :=
            Finset.sum_le_sum fun w _ => hpoint w
      _ = ε_hold * Z + ∑ w : W, (if w ∈ good then 0 else π w * η_bad) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ε_hold * Z + ∑ w : W, π w * η_bad := by
            have hle : (∑ w : W, if w ∈ good then 0 else π w * η_bad) ≤ ∑ w : W, π w * η_bad := by
              refine Finset.sum_le_sum fun w _ => ?_
              split_ifs <;> nlinarith [hπ_nonneg w]
            linarith
      _ = ε_hold * Z + (∑ w : W, π w) * η_bad := by rw [← Finset.sum_mul]
      _ ≤ ε_hold * Z + 1 * η_bad := by nlinarith
      _ = ε_hold * Z + η_bad := by ring
  have hdiv : (∑ w : W, π w * p_obs w * p_fail w) / Z ≤ (ε_hold * Z + η_bad) / Z :=
    div_le_div_of_nonneg_right hsum (le_of_lt hZ_pos)
  have hsplit : (ε_hold * Z + η_bad) / Z = ε_hold + η_bad / Z := by
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hZ_pos)]
  linarith

/-- 11. Calibrated Few-Probe State Identification Transfer Bound (P1-7):
    For a frozen `K`-state predictor on a new context, suppose optimal state `k_star : Fin K`
    has out-of-sample loss `outLoss k_star ≤ ε₀`, and selecting `k_hat ω : Fin K` via `t` calibration
    probes satisfies `calLoss ω (k_hat ω) ≤ calLoss ω k_star`. Then on every sample `ω`, if
    `outLoss (k_hat ω) > ε₀ + 2 * γ`, EITHER `calLoss ω k_star > outLoss k_star + γ` OR there exists
    a bad state `k` with `outLoss k > ε₀ + 2 * γ` and `calLoss ω k ≤ outLoss k - γ`. -/
theorem calibrated_transfer_state_identification_bound
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K : ℕ} (μ : Ω → ℝ) (outLoss : Fin K → ℝ) (calLoss : Ω → Fin K → ℝ)
    (k_hat : Ω → Fin K) (k_star : Fin K) (ε₀ γ : ℝ)
    (hμ_nonneg : ∀ ω, 0 ≤ μ ω)
    (hstar : outLoss k_star ≤ ε₀)
    (herm : ∀ ω, calLoss ω (k_hat ω) ≤ calLoss ω k_star) :
    (∑ ω ∈ Finset.univ.filter (fun ω => ε₀ + 2 * γ < outLoss (k_hat ω)), μ ω) ≤
      (∑ ω ∈ Finset.univ.filter (fun ω => outLoss k_star + γ < calLoss ω k_star), μ ω) +
      ∑ k ∈ Finset.univ.filter (fun k => ε₀ + 2 * γ < outLoss k),
        ∑ ω ∈ Finset.univ.filter (fun ω => calLoss ω k ≤ outLoss k - γ), μ ω := by
  classical
  have hpoint : ∀ ω : Ω,
      (if ε₀ + 2 * γ < outLoss (k_hat ω) then μ ω else 0) ≤
      (if outLoss k_star + γ < calLoss ω k_star then μ ω else 0) +
      ∑ k ∈ Finset.univ.filter (fun k => ε₀ + 2 * γ < outLoss k),
        if calLoss ω k ≤ outLoss k - γ then μ ω else 0 := by
    intro ω
    by_cases hfail : ε₀ + 2 * γ < outLoss (k_hat ω)
    · simp only [hfail, ↓reduceIte]
      by_cases hgood_dev : outLoss k_star + γ < calLoss ω k_star
      · simp only [hgood_dev, ↓reduceIte]
        have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k => ε₀ + 2 * γ < outLoss k),
            if calLoss ω k ≤ outLoss k - γ then μ ω else 0 :=
          Finset.sum_nonneg fun k _ => by split_ifs <;> linarith [hμ_nonneg ω]
        linarith
      · simp only [hgood_dev, ↓reduceIte, zero_add]
        push_neg at hgood_dev
        have hcal_hat : calLoss ω (k_hat ω) ≤ outLoss (k_hat ω) - γ := by
          have := herm ω
          linarith
        have hmem : k_hat ω ∈ Finset.univ.filter (fun k => ε₀ + 2 * γ < outLoss k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩
        calc
          μ ω = (if calLoss ω (k_hat ω) ≤ outLoss (k_hat ω) - γ then μ ω else 0) := by simp [hcal_hat]
          _ ≤ ∑ k ∈ Finset.univ.filter (fun k => ε₀ + 2 * γ < outLoss k),
                if calLoss ω k ≤ outLoss k - γ then μ ω else 0 :=
              Finset.single_le_sum
                (f := fun k => if calLoss ω k ≤ outLoss k - γ then μ ω else 0)
                (fun k _ => by dsimp only; split_ifs <;> linarith [hμ_nonneg ω]) hmem
    · simp only [hfail, ↓reduceIte]
      have h1 : 0 ≤ if outLoss k_star + γ < calLoss ω k_star then μ ω else 0 := by
        split_ifs <;> linarith [hμ_nonneg ω]
      have h2 : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k => ε₀ + 2 * γ < outLoss k),
          if calLoss ω k ≤ outLoss k - γ then μ ω else 0 :=
        Finset.sum_nonneg fun k _ => by split_ifs <;> linarith [hμ_nonneg ω]
      linarith
  calc
    (∑ ω ∈ Finset.univ.filter (fun ω => ε₀ + 2 * γ < outLoss (k_hat ω)), μ ω)
        = ∑ ω : Ω, if ε₀ + 2 * γ < outLoss (k_hat ω) then μ ω else 0 := Finset.sum_filter _ _
    _ ≤ ∑ ω : Ω, ((if outLoss k_star + γ < calLoss ω k_star then μ ω else 0) +
          ∑ k ∈ Finset.univ.filter (fun k => ε₀ + 2 * γ < outLoss k),
            if calLoss ω k ≤ outLoss k - γ then μ ω else 0) :=
        Finset.sum_le_sum fun ω _ => hpoint ω
    _ = (∑ ω : Ω, if outLoss k_star + γ < calLoss ω k_star then μ ω else 0) +
          ∑ k ∈ Finset.univ.filter (fun k => ε₀ + 2 * γ < outLoss k),
            ∑ ω : Ω, if calLoss ω k ≤ outLoss k - γ then μ ω else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = (∑ ω ∈ Finset.univ.filter (fun ω => outLoss k_star + γ < calLoss ω k_star), μ ω) +
          ∑ k ∈ Finset.univ.filter (fun k => ε₀ + 2 * γ < outLoss k),
            ∑ ω ∈ Finset.univ.filter (fun ω => calLoss ω k ≤ outLoss k - γ), μ ω := by
        rw [← Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun k _ => (Finset.sum_filter _ _).symm

open MeasureTheory

/-- Bayes splitting for a probability measure on an arbitrary measurable space of kernels.
The input functions are the observer likelihood and the conditional held-out failure rate.
Their product represents the joint conditional likelihood when the two blocks are
independent conditional on the kernel. -/
theorem integral_bayes_heldout_bound {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] (obs fail : W → ℝ) (good : Set W)
    (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (ho : Integrable obs μ) (hof : Integrable (fun w => obs w * fail w) μ)
    (ho0 : ∀ᵐ w ∂μ, 0 ≤ obs w) (hf1 : ∀ᵐ w ∂μ, fail w ≤ 1)
    (hg : ∀ w ∈ good, fail w ≤ ε) (hb : ∀ w ∉ good, obs w ≤ η)
    (hZ : 0 < ∫ w, obs w ∂μ) :
    (∫ w, obs w * fail w ∂μ) / (∫ w, obs w ∂μ) ≤ ε + η / (∫ w, obs w ∂μ) := by
  have hpoint : ∀ᵐ w ∂μ, obs w * fail w ≤ ε * obs w + η := by
    filter_upwards [ho0, hf1] with w hw0 hw1
    by_cases hw : w ∈ good
    · have := mul_le_mul_of_nonneg_left (hg w hw) hw0
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hw1 hw0
      have h2 := mul_nonneg hε hw0
      have h3 := hb w hw
      linarith
  have hm := ho.const_mul ε
  have hc : Integrable (fun _ : W => η) μ := integrable_const η
  have hi := integral_mono_ae hof (hm.add hc) hpoint
  apply (div_le_iff₀ hZ).2
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hZ)]
  simpa [integral_add hm hc, integral_const_mul] using hi
end TongWorld.ObserverConstraints
