import TongWorld.ObserverWorldConstraints
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded-loss observers on finite arrays

The state type K and readout type D play different roles.  D may be infinite.
Using an infimum avoids assuming a measurable choice of optimal readouts.
-/

noncomputable section
open scoped Classical
open MeasureTheory
namespace TongWorld.ObserverExtension

variable {I J Y K D E : Type*}

/-- A label per column and a prediction per row and label. -/
structure Code (I J K D : Type*) where
  label : J → K
  table : I → K → D

variable [Fintype I] [Fintype J]

def avg (f : I → J → ℝ) : ℝ :=
  (∑ i, ∑ j, f i j) / ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))

theorem avg_mono {f g : I → J → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem avg_add (f g : I → J → ℝ) :
    avg (fun i j => f i j + g i j) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_const [Nonempty I] [Nonempty J] (x : ℝ) :
    avg (fun (_ : I) (_ : J) => x) = x := by
  have hi : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hj : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, ← mul_assoc, hi, hj]

variable (loss : Y → D → ℝ) (X : I → J → Y)

def risk (u : Code I J K D) : ℝ :=
  avg (fun i j => loss (X i j) (u.table i (u.label j)))

def optimum (K : Type*) : ℝ :=
  sInf (Set.range (risk (K := K) loss X))

theorem optimum_le (h0 : ∀ y d, 0 ≤ loss y d) (u : Code I J K D) :
    optimum loss X K ≤ risk loss X u := by
  apply csInf_le _ (Set.mem_range_self u)
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact div_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 _ _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

variable [Nonempty K] [Nonempty D]

theorem le_optimum {t : ℝ} (h : ∀ u : Code I J K D, t ≤ risk loss X u) :
    t ≤ optimum loss X K := by
  obtain ⟨k⟩ := ‹Nonempty K›
  obtain ⟨d⟩ := ‹Nonempty D›
  let u : Code I J K D := ⟨fun _ => k, fun _ _ => d⟩
  apply le_csInf ⟨_, Set.mem_range_self u⟩
  rintro _ ⟨v, rfl⟩
  exact h v

/-- An arbitrary change of observations and readouts pays the mean loss envelope. -/
theorem compare (K : Type*) [Nonempty K] {Z : Type*} (loss' : Z → E → ℝ)
    (X' : I → J → Z) (round : D → E) (e : I → J → ℝ)
    (h0 : ∀ y d, 0 ≤ loss' y d)
    (herr : ∀ i j d, loss' (X' i j) (round d) ≤ loss (X i j) d + e i j) :
    optimum loss' X' K ≤ optimum loss X K + avg e := by
  apply sub_le_iff_le_add.mp
  apply le_optimum
  intro u
  let v : Code I J K E := ⟨u.label, fun i k => round (u.table i k)⟩
  apply sub_le_iff_le_add.mpr
  refine (optimum_le loss' X' h0 v).trans ?_
  unfold risk
  rw [← avg_add]
  exact avg_mono fun i j => herr i j (u.table i (u.label j))

variable [Nonempty I] [Nonempty J]

/-- Restricting predictions to a grid cannot help and loses at most its uniform rounding error. -/
theorem grid_cost (K : Type*) [Nonempty K] [Nonempty E] (point : E → D) (round : D → E)
    (h0 : ∀ y d, 0 ≤ loss y d) {ξ : ℝ}
    (hround : ∀ y d, loss y (point (round d)) ≤ loss y d + ξ) :
    optimum loss X K ≤ optimum (fun y k => loss y (point k)) X K ∧
    optimum (fun y k => loss y (point k)) X K ≤ optimum loss X K + ξ := by
  constructor
  · apply le_optimum
    intro u
    exact optimum_le loss X h0 ⟨u.label, fun i k => point (u.table i k)⟩
  · simpa only [avg_const] using compare loss X K (fun y k => loss y (point k)) X round
      (fun _ _ => ξ) (fun y k => h0 y (point k)) (fun i j d => hround (X i j) d)

omit [Nonempty I] [Nonempty J] in
theorem changed_cells (K : Type*) [Nonempty K] (X' : I → J → Y)
    (hbound : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (S : I → J → Prop) (hfix : ∀ i j, ¬S i j → X i j = X' i j) :
    |optimum loss X K - optimum loss X' K| ≤
      avg (fun i j => if S i j then 1 else 0) := by
  let e := fun i j => if S i j then (1 : ℝ) else 0
  have h0 : ∀ y d, 0 ≤ loss y d := fun y d => (hbound y d).1
  have hpair : ∀ i j d,
      loss (X i j) d ≤ loss (X' i j) d + e i j ∧
      loss (X' i j) d ≤ loss (X i j) d + e i j := by
    intro i j d
    by_cases h : S i j
    · simp only [e, if_pos h]
      constructor <;> linarith [(hbound (X i j) d).1, (hbound (X i j) d).2,
        (hbound (X' i j) d).1, (hbound (X' i j) d).2]
    · simp [e, h, hfix i j h]
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr
      (compare loss X' K loss X id e h0 (fun i j d => (hpair i j d).1))
  · exact sub_le_iff_le_add'.mpr
      (compare loss X K loss X' id e h0 (fun i j d => (hpair i j d).2))

theorem row_change (K : Type*) [Nonempty K] (X' : I → J → Y)
    (hbound : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (i₀ : I) (hfix : ∀ i j, i ≠ i₀ → X i j = X' i j) :
    |optimum loss X K - optimum loss X' K| ≤ 1 / (Fintype.card I : ℝ) := by
  refine (changed_cells loss X K X' hbound (fun i _ => i = i₀) hfix).trans_eq ?_
  have hj : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, mul_ite]
  field_simp
  ring

theorem column_change (K : Type*) [Nonempty K] (X' : I → J → Y)
    (hbound : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (j₀ : J) (hfix : ∀ i j, j ≠ j₀ → X i j = X' i j) :
    |optimum loss X K - optimum loss X' K| ≤ 1 / (Fintype.card J : ℝ) := by
  refine (changed_cells loss X K X' hbound (fun _ j => j = j₀) hfix).trans_eq ?_
  have hi : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul]
  field_simp

omit [Nonempty I] [Nonempty J] in
theorem cell_change (K : Type*) [Nonempty K] (X' : I → J → Y)
    (hbound : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (i₀ : I) (j₀ : J) (hfix : ∀ i j, ¬(i = i₀ ∧ j = j₀) → X i j = X' i j) :
    |optimum loss X K - optimum loss X' K| ≤
      1 / ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) := by
  refine (changed_cells loss X K X' hbound (fun i j => i = i₀ ∧ j = j₀) hfix).trans_eq ?_
  unfold avg
  congr 1
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
  · exact if_pos ⟨rfl, rfl⟩
  · intro j _ hj
    exact if_neg (fun h => hj h.2)
  · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hi h.1)
  · simp

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

omit [Nonempty I] [Nonempty J] [Nonempty A] [Nonempty B] in
private theorem swap_sums (f : I → J → A → B → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  calc
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Use one permutation for each position in the smaller grid. Cyclic shifts of
distinct offsets give a concrete family of subgrids without replacement. -/
def subgrid (r : A → Equiv.Perm I) (s : B → Equiv.Perm J) (i : I) (j : J) : A → B → Y :=
  fun a b => X (r a i) (s b j)

omit [Nonempty I] [Nonempty J] in
theorem average_subgrid (r : A → Equiv.Perm I) (s : B → Equiv.Perm J) (f : I → J → ℝ) :
    avg (fun i j => avg (subgrid f r s i j)) = avg f := by
  have hpair (a : A) (b : B) :
      (∑ i, ∑ j, f (r a i) (s b j)) = ∑ i, ∑ j, f i j := by
    simp_rw [fun i => Equiv.sum_comp (s b) (f (r a i))]
    exact Equiv.sum_comp (r a) (fun i => ∑ j, f i j)
  have ha : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, subgrid, ← Finset.sum_div]
  rw [swap_sums (fun i j a b => f (r a i) (s b j))]
  simp [hpair, nsmul_eq_mul, ← mul_assoc, ha, hb]

omit [Nonempty I] [Nonempty J] in
theorem optimum_average_subgrid (K : Type*) [Nonempty K] (h0 : ∀ y d, 0 ≤ loss y d)
    (r : A → Equiv.Perm I) (s : B → Equiv.Perm J) :
    avg (fun i j => optimum loss (subgrid X r s i j) K) ≤ optimum loss X K := by
  apply le_optimum
  intro u
  unfold risk
  rw [← average_subgrid r s (fun i j => loss (X i j) (u.table i (u.label j)))]
  apply avg_mono
  intro i j
  exact optimum_le loss (subgrid X r s i j) h0
    ⟨fun b => u.label (s b j), fun a k => u.table (r a i) k⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Restricting an optimizing code gives expectation monotonicity whenever
each sampled subgrid has the common smaller-grid mean. No independent
sampling of the different subgrids is needed. -/
theorem optimum_expectation_mono (K : Type*) [Nonempty K] (h0 : ∀ y d, 0 ≤ loss y d)
    (r : A → Equiv.Perm I) (s : B → Equiv.Perm J) (μ : Measure Ω) (data : Ω → I → J → Y)
    (hbig : Integrable (fun ω => optimum loss (data ω) K) μ)
    (hsmall : ∀ i j, Integrable (fun ω => optimum loss (subgrid (data ω) r s i j) K) μ)
    (t : ℝ) (ht : ∀ i j, (∫ ω, optimum loss (subgrid (data ω) r s i j) K ∂μ) = t) :
    t ≤ ∫ ω, optimum loss (data ω) K ∂μ := by
  let U := fun i j ω => optimum loss (subgrid (data ω) r s i j) K
  have hi (i : I) : Integrable (fun ω => ∑ j, U i j ω) μ :=
    integrable_finset_sum _ (fun j _ => hsmall i j)
  have hint : Integrable (fun ω => avg (fun i j => U i j ω)) μ :=
    (integrable_finset_sum _ (fun i _ => hi i)).div_const _
  have he : (∫ ω, avg (fun i j => U i j ω) ∂μ) = t := by
    unfold avg
    rw [integral_div, integral_finset_sum _ (fun i _ => hi i)]
    have he' (i : I) : (∫ ω, ∑ j, U i j ω ∂μ) = ∑ _ : J, t := by
      rw [integral_finset_sum _ (fun j _ => hsmall i j)]
      exact Finset.sum_congr rfl fun j _ => ht i j
    simp_rw [he']
    exact avg_const (I := I) (J := J) t
  exact he.ge.trans (integral_mono hint hbig fun ω =>
    optimum_average_subgrid loss (data ω) K h0 r s)


/-- The sum of squares for r row, c column and rc single-cell perturbations. -/
def varianceProxy (r c : ℕ) : ℝ :=
  1 / (r : ℝ) + 1 / (c : ℝ) + 1 / ((r : ℝ) * c)

theorem proxy_identity {r c : ℕ} (hr : 0 < r) (hc : 0 < c) :
    (r : ℝ) * (1 / (r : ℝ)) ^ 2 + c * (1 / (c : ℝ)) ^ 2 +
      ((r : ℝ) * c) * (1 / ((r : ℝ) * c)) ^ 2 = varianceProxy r c := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  unfold varianceProxy
  field_simp
  ring

def tail (r c : ℕ) (ε : ℝ) : ℝ := Real.exp (-2 * ε ^ 2 / varianceProxy r c)

def passes {M : ℕ} (H : Fin M → Ω → ℝ) (δ : ℝ) : Set Ω :=
  ⋃ m, {ω | H m ω ≤ δ}

def fails (G : Ω → ℝ) (δ ε : ℝ) : Set Ω :=
  {ω | δ + 2 * ε < G ω}

/-- The explicit finite bound for a mixture of conditional laws. The input
tails concern one patch at a time. The result permits arbitrary overlap
between training patches, but requires conditional factorization of the
training and test events. This result uses concentration as an input. -/
theorem heldout_of_tails {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : W → Measure Ω)
    (hprob : ∀ w, IsProbabilityMeasure (ν w)) {r c a b M : ℕ}
    (δ ε : ℝ) (H : W → Fin M → Ω → ℝ) (G : W → Ω → ℝ) (h k : W → ℝ)
    (hmono : ∀ w, k w ≤ h w)
    (hlow : ∀ w m, (ν w).real {ω | H w m ω ≤ h w - ε} ≤ tail r c ε)
    (hup : ∀ w, (ν w).real {ω | k w + ε < G w ω} ≤ tail a b ε)
    (hind : ∀ w, (ν w).real (passes (H w) δ ∩ fails (G w) δ ε) =
      (ν w).real (passes (H w) δ) * (ν w).real (fails (G w) δ ε))
    (hobs : Integrable (fun w => (ν w).real (passes (H w) δ)) μ)
    (hjoint : Integrable (fun w =>
      (ν w).real (passes (H w) δ ∩ fails (G w) δ ε)) μ)
    (hz : 0 < ∫ w, (ν w).real (passes (H w) δ) ∂μ) :
    (∫ w, (ν w).real (passes (H w) δ ∩ fails (G w) δ ε) ∂μ) /
      (∫ w, (ν w).real (passes (H w) δ) ∂μ) ≤
      tail a b ε + M * tail r c ε / (∫ w, (ν w).real (passes (H w) δ) ∂μ) := by
  simp_rw [hind] at hjoint ⊢
  apply ObserverConstraints.integral_bayes_heldout_bound μ
    (fun w => (ν w).real (passes (H w) δ))
    (fun w => (ν w).real (fails (G w) δ ε))
    {w | h w ≤ δ + ε} _ _ (Real.exp_pos _).le
    (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hobs hjoint
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg) _ _ _ hz
  · exact Filter.Eventually.of_forall fun w => by
      letI := hprob w
      exact measureReal_le_one
  · intro w hw
    letI := hprob w
    change h w ≤ δ + ε at hw
    refine (measureReal_mono ?_).trans (hup w)
    intro ω hω
    change δ + 2 * ε < G w ω at hω
    change k w + ε < G w ω
    linarith [hmono w]
  · intro w hw
    letI := hprob w
    change ¬ h w ≤ δ + ε at hw
    calc
      _ ≤ ∑ m, (ν w).real {ω | H w m ω ≤ δ} :=
        measureReal_iUnion_fintype_le (fun m => {ω | H w m ω ≤ δ})
      _ ≤ ∑ _ : Fin M, tail r c ε := by
        refine Finset.sum_le_sum fun m _ => (measureReal_mono ?_).trans (hlow w m)
        intro ω hω
        change H w m ω ≤ δ at hω
        change H w m ω ≤ h w - ε
        linarith
      _ = _ := by simp [nsmul_eq_mul, tail]


open Filter
open scoped Topology

section Limits

variable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ → Ω → ℝ) (q : Ω → ℝ)

/-- Convergence of the evidence given bounded likelihoods converging a.e. -/
theorem evidence_limit
    (hp : ∀ n, Integrable (p n) μ) (hb : ∀ n ω, |p n ω| ≤ 1)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => p n ω) atTop (𝓝 (q ω))) :
    Tendsto (fun n => ∫ ω, p n ω ∂μ) atTop (𝓝 (∫ ω, q ω ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hp n).aestronglyMeasurable) (integrable_const _) _ ht
  exact fun n => Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb n ω

/-- Posterior densities converge in L1, allowing vanishing evidence at finitely
many indices. For a threshold event q is its indicator. -/
theorem posterior_L1
    (hp : ∀ n, Integrable (p n) μ) (hq : Integrable q μ)
    (hb : ∀ n ω, |p n ω| ≤ 1) (hbq : ∀ ω, |q ω| ≤ 1)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => p n ω) atTop (𝓝 (q ω)))
    (hz : 0 < ∫ ω, q ω ∂μ) :
    (∀ᶠ n in atTop, 0 < ∫ ω, p n ω ∂μ) ∧
    Tendsto (fun n => ∫ ω, |p n ω / (∫ w, p n w ∂μ) - q ω / (∫ w, q w ∂μ)| ∂μ)
      atTop (𝓝 0) := by
  let Z := fun n => ∫ ω, p n ω ∂μ
  let z := ∫ ω, q ω ∂μ
  have hZ : Tendsto Z atTop (𝓝 z) := evidence_limit μ p q hp hb ht
  have hpos : ∀ᶠ n in atTop, z / 2 < Z n := hZ.eventually (lt_mem_nhds (half_lt_self hz))
  have hhalf : 0 < z / 2 := half_pos hz
  refine ⟨hpos.mono fun _ hn => hhalf.trans hn, ?_⟩
  let F := fun n ω => |p n ω / Z n - q ω / z|
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ :=
    Eventually.of_forall fun n =>
      (((hp n).div_const (Z n)).sub (hq.div_const z)).abs.aestronglyMeasurable
  have hbound : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ 1 / (z / 2) + 1 / z := by
    filter_upwards [hpos] with n hn
    refine Eventually.of_forall fun ω => ?_
    simp only [F, Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (hhalf.trans hn), abs_of_pos hz]
    exact add_le_add (div_le_div₀ zero_le_one (hb n ω) hhalf hn.le)
      (div_le_div_of_nonneg_right (hbq ω) hz.le)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    filter_upwards [ht] with ω hw
    have ht' := ((hw.div hZ hz.ne').sub_const (q ω / z)).abs
    simpa only [F, sub_self, abs_zero] using ht'
  have hh := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => (0 : ℝ)) (fun _ => 1 / (z / 2) + 1 / z)
    hmeas hbound (integrable_const _) hlim
  simpa only [integral_zero] using hh

/-- If conditional test failure tends to zero wherever the limiting likelihood
is nonzero, the posterior test failure tends to zero. -/
theorem failure_limit (fail : ℕ → Ω → ℝ)
    (hp : ∀ n, Integrable (p n) μ) (hb : ∀ n ω, |p n ω| ≤ 1)
    (hf : ∀ n, Integrable (fun ω => p n ω * fail n ω) μ)
    (hf1 : ∀ n ω, |fail n ω| ≤ 1)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => p n ω) atTop (𝓝 (q ω)))
    (htf : ∀ᵐ ω ∂μ, q ω ≠ 0 → Tendsto (fun n => fail n ω) atTop (𝓝 0))
    (hz : 0 < ∫ ω, q ω ∂μ) :
    Tendsto (fun n => (∫ ω, p n ω * fail n ω ∂μ) / (∫ ω, p n ω ∂μ)) atTop (𝓝 0) := by
  have hprod : ∀ᵐ ω ∂μ, Tendsto (fun n => p n ω * fail n ω) atTop (𝓝 0) := by
    filter_upwards [ht, htf] with ω hw hw'
    by_cases h : q ω = 0
    · rw [h] at hw
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_)
        ((tendsto_zero_iff_abs_tendsto_zero _).mp hw)
      simp only [Function.comp_apply]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf1 n ω)
    · simpa only [mul_zero] using hw.mul (hw' h)
  have hprod1 : ∀ n ω, |p n ω * fail n ω| ≤ 1 := fun n ω => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 n ω)).trans (hb n ω)
  have ht' := evidence_limit μ (fun n ω => p n ω * fail n ω) (fun _ => 0) hf hprod1 hprod
  simpa only [integral_zero, zero_div] using
    ht'.div (evidence_limit μ p q hp hb ht) hz.ne'

end Limits
end TongWorld.ObserverExtension
