import TongWorld.Variational

/-! # Configuration-volume crystallization -/

namespace TongWorld

open scoped BigOperators

noncomputable section

def overlapK (a b : ℝ) : ℝ := Real.cos (a - b) ^ 2

def avgCompatibility {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)^2) * ∑ i, ∑ j, overlapK (θ i) (θ j)

def nematicCos {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j, Real.cos (2 * θ j)

def nematicSin {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j, Real.sin (2 * θ j)

def orderParam {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  Real.sqrt (nematicCos θ ^ 2 + nematicSin θ ^ 2)

private theorem overlapK_twice (a b : ℝ) :
    2 * overlapK a b =
      1 + (Real.cos (2*a) * Real.cos (2*b) + Real.sin (2*a) * Real.sin (2*b)) := by
  rw [← Real.cos_sub, ← mul_sub, Real.cos_two_mul, overlapK]
  ring

theorem overlap_compatibility_identity {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    avgCompatibility θ = (1 + orderParam θ ^ 2) / 2 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold avgCompatibility orderParam nematicCos nematicSin
  rw [Real.sq_sqrt (by positivity)]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun i _ => Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
      (fun j _ => overlapK_twice (θ i) (θ j)))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul] at hs
  apply (mul_left_cancel₀ (show (n : ℝ)^2 ≠ 0 by positivity))
  rw [show (n : ℝ)^2 * (1 / (n : ℝ)^2 * (∑ i, ∑ j, overlapK (θ i) (θ j))) =
    ∑ i, ∑ j, overlapK (θ i) (θ j) by field_simp]
  field_simp [h]
  linear_combination hs * (n : ℝ)^2

theorem orderParam_bounds {n : ℕ} (θ : Fin n → ℝ) :
    0 ≤ orderParam θ ∧ orderParam θ ≤ 1 := by
  have hp : 0 ≤ orderParam θ := Real.sqrt_nonneg _
  refine ⟨hp, ?_⟩
  by_cases hn : n = 0
  · subst n
    simp [orderParam, nematicCos, nematicSin]
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hi := overlap_compatibility_identity (Nat.pos_of_ne_zero hn) θ
    have hsum : (∑ i, ∑ j, overlapK (θ i) (θ j)) ≤ (n : ℝ)^2 := by
      calc
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            unfold overlapK
            nlinarith [Real.sin_sq_add_cos_sq (θ i - θ j), sq_nonneg (Real.sin (θ i - θ j))]
        _ = _ := by simp [pow_two]
    have hav : avgCompatibility θ ≤ 1 := by
      unfold avgCompatibility
      calc
        _ ≤ (1 / (n : ℝ)^2) * (n : ℝ)^2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := by field_simp
    nlinarith

theorem avgCompatibility_bounds {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    1/2 ≤ avgCompatibility θ ∧ avgCompatibility θ ≤ 1 := by
  rw [overlap_compatibility_identity hn]
  obtain ⟨h0, h1⟩ := orderParam_bounds θ
  constructor <;> nlinarith [sq_nonneg (orderParam θ)]

def flipPhase {n : ℕ} (σ : Fin n → Bool) (θ : Fin n → ℝ) (j : Fin n) : ℝ :=
  if σ j then θ j + Real.pi else θ j

theorem nematic_z2_invariance {n : ℕ} (σ : Fin n → Bool) (θ : Fin n → ℝ) :
    orderParam (flipPhase σ θ) = orderParam θ ∧
    avgCompatibility (flipPhase σ θ) = avgCompatibility θ := by
  have hc (j : Fin n) : Real.cos (2 * flipPhase σ θ j) = Real.cos (2 * θ j) := by
    cases h : σ j <;> simp [flipPhase, h, mul_add, Real.cos_add_two_pi]
  have hs (j : Fin n) : Real.sin (2 * flipPhase σ θ j) = Real.sin (2 * θ j) := by
    cases h : σ j <;> simp [flipPhase, h, mul_add, Real.sin_add_two_pi]
  have ho : orderParam (flipPhase σ θ) = orderParam θ := by
    simp only [orderParam, nematicCos, nematicSin, hc, hs]
  refine ⟨ho, ?_⟩
  by_cases hn : 0 < n
  · rw [overlap_compatibility_identity hn, overlap_compatibility_identity hn, ho]
  · have : n = 0 := by omega
    subst n
    simp [avgCompatibility]

theorem microscopic_conditional_entropy_exact (n : ℕ) :
    -(∑ _σ : Fin n → Bool, (1 / (2 : ℝ)^n) * Real.log (1 / (2 : ℝ)^n)) =
      (n : ℝ) * Real.log 2 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow]
  field_simp

def besselI0 (h : ℝ) : ℝ :=
  ∑' k : ℕ, (h^2 / 4)^k / (k.factorial : ℝ)^2

def besselI1 (h : ℝ) : ℝ :=
  (h / 2) * ∑' k : ℕ, (h^2 / 4)^k / ((k.factorial : ℝ)^2 * (k+1 : ℕ))

private theorem bessel_series_summable (h : ℝ) :
    Summable (fun k : ℕ => (h^2 / 4)^k / (k.factorial : ℝ)^2) := by
  refine Summable.of_nonneg_of_le (f := fun k : ℕ => (h^2 / 4)^k / (k.factorial : ℝ)) ?_ ?_ ?_
  · intro k
    positivity
  · intro k
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hk : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    simpa [pow_two] using mul_le_mul_of_nonneg_left hk (show 0 ≤ (k.factorial : ℝ) by positivity)
  · exact Real.summable_pow_div_factorial _

theorem besselI0_hasSum (h : ℝ) :
    HasSum (fun k : ℕ => (h^2 / 4)^k / (k.factorial : ℝ)^2) (besselI0 h) :=
  (bessel_series_summable h).hasSum

theorem besselI1_hasSum (h : ℝ) :
    HasSum (fun k : ℕ => (h / 2) * ((h^2 / 4)^k / ((k.factorial : ℝ)^2 * (k+1 : ℕ))))
      (besselI1 h) := by
  have hs : Summable (fun k : ℕ => (h^2 / 4)^k / ((k.factorial : ℝ)^2 * (k+1 : ℕ))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (bessel_series_summable h)
    intro k
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    nlinarith [mul_nonneg (sq_nonneg (k.factorial : ℝ)) (Nat.cast_nonneg (α := ℝ) k)]
  exact hs.hasSum.mul_left _

theorem besselI0_ge_one (h : ℝ) : 1 ≤ besselI0 h := by
  simpa using (bessel_series_summable h).le_tsum 0 (fun _ _ => by positivity)

theorem besselI0_zero : besselI0 0 = 1 := by
  unfold besselI0
  rw [tsum_eq_single 0]
  · norm_num
  · intro k hk
    simp [zero_pow hk]

set_option maxHeartbeats 800000 in
theorem besselI0_hasDerivAt (h : ℝ) : HasDerivAt besselI0 (besselI1 h) h := by
  let g (k : ℕ) (y : ℝ) := (y^2/4)^(k+1) / ((k+1).factorial : ℝ)^2
  let g' (k : ℕ) (y : ℝ) := (y/2) * ((y^2/4)^k / ((k.factorial : ℝ)^2 * (k+1 : ℕ)))
  let R := |h| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let u (k : ℕ) := (R/2) * ((R^2/4)^k / ((k.factorial : ℝ)^2 * (k+1 : ℕ)))
  have hu : Summable u := (besselI1_hasSum R).summable
  have hd (k : ℕ) (y : ℝ) : HasDerivAt (g k) (g' k y) y := by
    have h₀ : HasDerivAt (fun y : ℝ => y^2/4) (y/2) y := by
      convert ((hasDerivAt_id y).pow 2).div_const 4 using 1
      simp only [id, Nat.cast_ofNat]
      ring
    convert (h₀.pow (k+1)).div_const (((k+1).factorial : ℝ)^2) using 1
    simp only [g', Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hk : (↑(k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk]
    ring
  have hb (k : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-R) R) : ‖g' k y‖ ≤ u k := by
    have ha : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    have hp : y^2/4 ≤ R^2/4 := by
      rw [← sq_abs y]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) ha 2) (by norm_num)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ y^2/4) hp k
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_ofNat,
      abs_of_nonneg (show 0 ≤ (y^2/4)^k by positivity),
      abs_of_nonneg (show 0 ≤ (k.factorial : ℝ)^2 * (k+1 : ℕ) by positivity)]
    exact mul_le_mul (div_le_div_of_nonneg_right ha (by norm_num))
      (div_le_div_of_nonneg_right hpow (by positivity))
      (by positivity) (by positivity)
  have hh : h ∈ Set.Ioo (-R) R := by
    exact ⟨by dsimp [R]; linarith [neg_abs_le h], by dsimp [R]; linarith [le_abs_self h]⟩
  have hgs : Summable (fun k => g k h) :=
    (summable_nat_add_iff 1).mpr (bessel_series_summable h)
  have hder := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected (fun k y _ => hd k y) hb hh hgs hh
  have he (y : ℝ) : besselI0 y = 1 + ∑' k, g k y := by
    unfold besselI0
    rw [(bessel_series_summable y).tsum_eq_zero_add]
    simp [g]
  have hder' := hder.const_add 1
  change HasDerivAt (fun y => 1 + ∑' k, g k y) (∑' k, g' k h) h at hder'
  have hv : (∑' k, g' k h) = besselI1 h := (besselI1_hasSum h).tsum_eq
  rw [hv] at hder'
  rwa [show besselI0 = (fun y => 1 + ∑' k, g k y) from funext he]

open MeasureTheory intervalIntegral in
private theorem cosine_exp_integral_series (h : ℝ) (r : ℕ) :
    (∫ x in (0 : ℝ)..2*Real.pi, Real.cos x ^ r * Real.exp (h * Real.cos x)) =
      ∑' n : ℕ, (h^n / (n.factorial : ℝ)) *
        ∫ x in (0 : ℝ)..2*Real.pi, Real.cos x ^ (r+n) := by
  let b := 2*Real.pi
  let f (n : ℕ) (x : ℝ) := (h^n / (n.factorial : ℝ)) * Real.cos x ^ (r+n)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hf (n : ℕ) : Continuous (f n) := by dsimp [f]; fun_prop
  have hint (n : ℕ) : Integrable (f n) (volume.restrict (Set.Ioc 0 b)) :=
    ((hf n).intervalIntegrable 0 b).1
  have hbound (n : ℕ) (x : ℝ) : ‖f n x‖ ≤ |h|^n / (n.factorial : ℝ) := by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩))
  have hs : Summable (fun n : ℕ => ∫ x in Set.Ioc 0 b, ‖f n x‖) := by
    apply Summable.of_nonneg_of_le (f := fun n : ℕ => (|h|^n / (n.factorial : ℝ)) * b)
      (fun n => integral_nonneg fun x => norm_nonneg _) ?_ ((Real.summable_pow_div_factorial |h|).mul_right b)
    intro n
    rw [← intervalIntegral.integral_of_le hb]
    have hi := intervalIntegral.integral_mono_on (μ := volume) hb ((hf n).norm.intervalIntegrable 0 b)
      (continuous_const.intervalIntegrable 0 b) (fun x _ => hbound n x)
    simpa [div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using hi
  have hsum (x : ℝ) : (∑' n, f n x) = Real.cos x ^ r * Real.exp (h * Real.cos x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold f
    rw [pow_add, mul_pow]
    ring
  have he := integral_tsum_of_summable_integral_norm hint hs
  simp_rw [hsum, ← intervalIntegral.integral_of_le hb] at he
  simp_rw [f, intervalIntegral.integral_const_mul] at he
  exact he.symm

private def normalizedCosMoment (n : ℕ) : ℝ :=
  (∫ x in (0 : ℝ)..2*Real.pi, Real.cos x ^ n) / ((2*Real.pi) * (n.factorial : ℝ))

private theorem normalizedCosMoment_step (n : ℕ) :
    normalizedCosMoment (n+2) = normalizedCosMoment n / ((n+2 : ℕ) : ℝ)^2 := by
  unfold normalizedCosMoment
  rw [integral_cos_pow]
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_self, zero_div, zero_add,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hπ := Real.pi_pos.ne'
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hπ, h₁, h₂, show (n : ℝ)+1+1 = n+2 by ring]
  ring

private theorem normalizedCosMoment_even (k : ℕ) :
    normalizedCosMoment (2*k) = 1 / ((4:ℝ)^k * (k.factorial : ℝ)^2) := by
  induction k with
  | zero =>
    unfold normalizedCosMoment
    simp [intervalIntegral.integral_const, Real.pi_ne_zero]
  | succ k ih =>
    rw [Nat.mul_succ, normalizedCosMoment_step, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ 4]
    push_cast
    field_simp
    ring

private theorem normalizedCosMoment_odd (k : ℕ) :
    normalizedCosMoment (2*k+1) = 0 := by
  induction k with
  | zero =>
    simp [normalizedCosMoment, integral_cos, Real.sin_two_pi]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, normalizedCosMoment_step, ih, zero_div]

private theorem cosine_exp_normalized_series (h : ℝ) (r : ℕ) :
    (1/(2*Real.pi)) * (∫ x in (0 : ℝ)..2*Real.pi, Real.cos x ^ r * Real.exp (h * Real.cos x)) =
      ∑' n : ℕ, h^n * ((r+n).factorial : ℝ) / (n.factorial : ℝ) *
        normalizedCosMoment (r+n) := by
  rw [cosine_exp_integral_series, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold normalizedCosMoment
  field_simp [Real.pi_ne_zero]
  ring

theorem besselI0_eq_circle_integral (h : ℝ) :
    besselI0 h = (1/(2*Real.pi)) * ∫ x in (0 : ℝ)..2*Real.pi, Real.exp (h * Real.cos x) := by
  have hs := cosine_exp_normalized_series h 0
  simp only [pow_zero, one_mul, zero_add] at hs
  rw [hs]
  have he (k : ℕ) :
      h^(2*k) * ((2*k).factorial : ℝ) / ((2*k).factorial : ℝ) *
        normalizedCosMoment (2*k) = (h^2/4)^k / (k.factorial : ℝ)^2 := by
    rw [normalizedCosMoment_even, pow_mul, div_pow]
    field_simp
  have ho (k : ℕ) :
      h^(2*k+1) * ((2*k+1).factorial : ℝ) / ((2*k+1).factorial : ℝ) *
        normalizedCosMoment (2*k+1) = 0 := by rw [normalizedCosMoment_odd, mul_zero]
  rw [← tsum_even_add_odd (by simpa only [he] using bessel_series_summable h)
    (by simp only [ho]; exact summable_zero)]
  simp only [he, ho, tsum_zero, add_zero, besselI0]

theorem besselI1_eq_circle_integral (h : ℝ) :
    besselI1 h = (1/(2*Real.pi)) *
      ∫ x in (0 : ℝ)..2*Real.pi, Real.cos x * Real.exp (h * Real.cos x) := by
  rw [show (fun x => Real.cos x * Real.exp (h * Real.cos x)) =
      (fun x => Real.cos x ^ 1 * Real.exp (h * Real.cos x)) by simp]
  rw [cosine_exp_normalized_series]
  have he (k : ℕ) :
      h^(2*k) * ((1+2*k).factorial : ℝ) / ((2*k).factorial : ℝ) *
        normalizedCosMoment (1+2*k) = 0 := by
    rw [add_comm 1, normalizedCosMoment_odd, mul_zero]
  have ho (k : ℕ) :
      h^(2*k+1) * ((1+(2*k+1)).factorial : ℝ) / ((2*k+1).factorial : ℝ) *
        normalizedCosMoment (1+(2*k+1)) =
        (h/2) * ((h^2/4)^k / ((k.factorial : ℝ)^2 * (k+1 : ℕ))) := by
    rw [show 1+(2*k+1) = 2*(k+1) by omega, normalizedCosMoment_even,
      show 2*(k+1) = (2*k+1)+1 by omega, Nat.factorial_succ,
      Nat.factorial_succ k, pow_succ (4 : ℝ), pow_succ h, pow_mul, div_pow]
    push_cast
    field_simp
    ring
  rw [← tsum_even_add_odd (by simp only [he]; exact summable_zero)
    (by simpa only [ho] using (besselI1_hasSum h).summable)]
  simp only [he, ho, tsum_zero, zero_add, (besselI1_hasSum h).tsum_eq]

def besselRatio (h : ℝ) := besselI1 h / besselI0 h

private def circleMoment (r : ℕ) (h : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..2*Real.pi, Real.cos x ^ r * Real.exp (h * Real.cos x)

open MeasureTheory Set Filter in
private theorem circleMoment_derivative (r : ℕ) (h : ℝ) :
    HasDerivAt (circleMoment r) (circleMoment (r+1) h) h := by
  let F (t x : ℝ) := Real.cos x ^ r * Real.exp (t * Real.cos x)
  let G (t x : ℝ) := Real.cos x ^ (r+1) * Real.exp (t * Real.cos x)
  have hF (t : ℝ) : Continuous (F t) := by dsimp [F]; fun_prop
  have hG (t : ℝ) : Continuous (G t) := by dsimp [G]; fun_prop
  have hd (t x : ℝ) : HasDerivAt (fun s => F s x) (G t x) t := by
    convert (((hasDerivAt_id t).mul_const (Real.cos x)).exp).const_mul (Real.cos x ^ r) using 1
    simp only [G, pow_succ, id]
    ring
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := G) (bound := fun _ => Real.exp (|h|+1))
    (by norm_num : 0 < (1:ℝ)) (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF h).intervalIntegrable _ _) (hG h).aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) (Eventually.of_forall fun x _ t _ => hd t x)).2
  refine Eventually.of_forall fun x _ t ht => ?_
  have ht' : |t-h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hab : |t| ≤ |h|+1 := by
    have htri := abs_add_le (t-h) h
    rw [sub_add_cancel] at htri
    linarith
  have hc : |Real.cos x| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have htx : t * Real.cos x ≤ |h|+1 := by
    calc
      _ ≤ |t * Real.cos x| := le_abs_self _
      _ = |t| * |Real.cos x| := abs_mul _ _
      _ ≤ |t| := mul_le_of_le_one_right (abs_nonneg _) hc
      _ ≤ _ := hab
  simp only [G, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le
    (pow_le_one₀ (abs_nonneg _) hc)).trans (Real.exp_le_exp.mpr htx)

private theorem besselRatio_eq_moments (h : ℝ) :
    besselRatio h = circleMoment 1 h / circleMoment 0 h := by
  rw [besselRatio, besselI0_eq_circle_integral, besselI1_eq_circle_integral]
  have hc : (1/(2*Real.pi) : ℝ) ≠ 0 := by positivity
  simpa [circleMoment] using mul_div_mul_left (circleMoment 1 h) (circleMoment 0 h) hc

private theorem circleMoment_zero_pos (h : ℝ) : 0 < circleMoment 0 h := by
  have hpos : 0 < besselI0 h := zero_lt_one.trans_le (besselI0_ge_one h)
  rw [besselI0_eq_circle_integral] at hpos
  have he : circleMoment 0 h = ∫ x in (0 : ℝ)..2*Real.pi, Real.exp (h * Real.cos x) := by
    simp [circleMoment]
  rw [← he] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

private theorem circleMoment_one_lt_zero (h : ℝ) : circleMoment 1 h < circleMoment 0 h := by
  have hI : (0 : ℝ) < 2*Real.pi := by positivity
  have h := intervalIntegral.integral_pos hI
    (f := fun x => Real.exp (h * Real.cos x) - Real.cos x * Real.exp (h * Real.cos x))
    (by fun_prop)
    (fun x _ => sub_nonneg.mpr (mul_le_of_le_one_left (Real.exp_pos _).le (Real.cos_le_one x)))
    ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, by simp; linarith [Real.exp_pos (-h)]⟩
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  simpa [circleMoment, sub_pos] using h

theorem besselRatio_positive_derivative (h : ℝ) : 0 < deriv besselRatio h := by
  let Z := circleMoment 0 h
  let M := circleMoment 1 h
  let a := M/Z
  have hz : 0 < Z := circleMoment_zero_pos h
  have hd := (circleMoment_derivative 1 h).div (circleMoment_derivative 0 h) hz.ne'
  have he : besselRatio = fun h => circleMoment 1 h / circleMoment 0 h :=
    funext besselRatio_eq_moments
  rw [he, hd.deriv]
  have hIdentity :
      (∫ x in (0 : ℝ)..2*Real.pi, (Real.cos x - a)^2 * Real.exp (h * Real.cos x)) =
        circleMoment 2 h - 2*a*M + a^2*Z := by
    simp only [sub_sq, sub_add_eq_add_sub, add_mul, sub_mul]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
       (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
       (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
    simp [circleMoment, Z, M]
    simp_rw [show ∀ x : ℝ, Real.cos x * (a * Real.exp (h * Real.cos x)) =
      a * (Real.cos x * Real.exp (h * Real.cos x)) from fun x => by ring,
      intervalIntegral.integral_const_mul]
  have hpos : 0 < ∫ x in (0 : ℝ)..2*Real.pi,
      (Real.cos x - a)^2 * Real.exp (h * Real.cos x) := by
    refine intervalIntegral.integral_pos (by positivity) (by fun_prop)
      (fun x _ => by positivity) ?_
    by_cases ha : a = 1
    · refine ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
      simp only [Real.cos_pi, ha]
      positivity
    · exact ⟨0, ⟨le_rfl, by positivity⟩, mul_pos (sq_pos_of_ne_zero
        (by simpa using sub_ne_zero.mpr (Ne.symm ha))) (Real.exp_pos _)⟩
  rw [hIdentity] at hpos
  have hnum : 0 < circleMoment 2 h * Z - M * M := by
    have hmul := mul_pos hz hpos
    have hEq : Z * (circleMoment 2 h - 2*a*M + a^2*Z) =
        circleMoment 2 h * Z - M*M := by
      dsimp only [a]
      field_simp [hz.ne']
      ring
    rwa [hEq] at hmul
  exact div_pos hnum (sq_pos_of_pos hz)

theorem besselRatio_strictMono_range :
    besselRatio 0 = 0 ∧ (∀ h ≥ 0, 0 ≤ besselRatio h ∧ besselRatio h < 1) ∧
    StrictMonoOn besselRatio (Set.Ici 0) := by
  have hC : Continuous besselRatio := by
    rw [show besselRatio = fun h => circleMoment 1 h / circleMoment 0 h from
      funext besselRatio_eq_moments]
    exact continuous_iff_continuousAt.mpr fun h =>
      (circleMoment_derivative 1 h).continuousAt.div (circleMoment_derivative 0 h).continuousAt
        (circleMoment_zero_pos h).ne'
  have hs := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hC.continuousOn
    (fun h _ => besselRatio_positive_derivative h)
  have hz : besselRatio 0 = 0 := by simp [besselRatio, besselI1]
  refine ⟨hz, fun h hh => ⟨?_, ?_⟩, hs⟩
  · rw [← hz]
    exact hs.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
  · rw [besselRatio_eq_moments, div_lt_one (circleMoment_zero_pos h)]
    exact circleMoment_one_lt_zero h

private def besselWeight (x : ℝ) (k : ℕ) : ℝ := x^k / (k.factorial : ℝ)^2

private def besselWeighted (x : ℝ) (k : ℕ) : ℝ :=
  besselWeight x k / ((k+1 : ℕ) : ℝ)

def besselSeriesRatio (x : ℝ) : ℝ :=
  (∑' k, besselWeighted x k) / (∑' k, besselWeight x k)

private theorem besselWeight_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (besselWeight x) := by
  have he : (2*Real.sqrt x)^2/4 = x := by
    nlinarith [Real.sq_sqrt hx]
  simpa only [he, besselWeight] using bessel_series_summable (2*Real.sqrt x)

private theorem besselWeighted_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (besselWeighted x) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold besselWeighted besselWeight; positivity)
    _ (besselWeight_summable hx)
  intro k
  unfold besselWeighted
  apply div_le_self (by unfold besselWeight; positivity)
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)

private theorem besselWeight_tsum_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < ∑' k, besselWeight x k := by
  have h := (besselWeight_summable hx).le_tsum 0
    (fun k _ => by unfold besselWeight; positivity)
  norm_num [besselWeight] at h
  exact zero_lt_one.trans_le (by simpa [besselWeight] using h)

theorem bessel_ratio_div_h_strictAnti : StrictAntiOn besselSeriesRatio (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  let D (p : ℕ × ℕ) :=
    besselWeighted x p.1 * besselWeight y p.2 - besselWeight x p.1 * besselWeighted y p.2
  let e := Equiv.prodComm ℕ ℕ
  have hxW := besselWeight_summable hx'
  have hyW := besselWeight_summable hy'
  have hxB := besselWeighted_summable hx'
  have hyB := besselWeighted_summable hy'
  have hs₁ := summable_mul_of_summable_norm hxB.norm hyW.norm
  have hs₂ := summable_mul_of_summable_norm hxW.norm hyB.norm
  have hs : Summable D := hs₁.sub hs₂
  have he : Summable (fun p => D (e p)) := e.summable_iff.mpr hs
  have hpow (j k : ℕ) (hjk : j ≤ k) : x^j * y^k - x^k * y^j ≥ 0 := by
    rw [show k = j + (k-j) by omega, pow_add y, pow_add x]
    have h := mul_nonneg (show 0 ≤ x^j*y^j by positivity)
      (sub_nonneg.mpr (pow_le_pow_left₀ hx' hxy.le (k-j)))
    linarith only [show x^j * (y^j * y^(j+(k-j)-j)) -
       x^j * x^(j+(k-j)-j) * y^j = (x^j*y^j) * (y^(k-j)-x^(k-j)) by
        rw [Nat.add_sub_cancel_left]; ring, h]
  have hnonneg : ∀ p, 0 ≤ D p + D (e p) := by
    have haux (j k : ℕ) (hjk : j ≤ k) : 0 ≤ D (j,k) + D (k,j) := by
      have hj : (0 : ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
      have hk : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
      have hjk' : ((j+1 : ℕ) : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hjk
      have heq : D (j,k) + D (k,j) =
          ((x^j*y^k-x^k*y^j) * (1/((j+1 : ℕ) : ℝ) - 1/((k+1 : ℕ) : ℝ))) /
            ((j.factorial : ℝ)^2 * (k.factorial : ℝ)^2) := by
        dsimp [D, besselWeight, besselWeighted]
        field_simp [hj.ne', hk.ne']
        ring
      rw [heq]
      exact div_nonneg (mul_nonneg (hpow j k hjk)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hj hjk'))) (by positivity)
    rintro ⟨j, k⟩
    rcases le_total j k with hj | hk
    · exact haux j k hj
    · simpa only [add_comm (D (k,j))] using haux k j hk
  have hpos : 0 < D (0,1) + D (e (0,1)) := by
    norm_num [D, e, besselWeight, besselWeighted]
    linarith
  have h := (hs.add he).tsum_pos hnonneg (0,1) hpos
  rw [hs.tsum_add he, e.tsum_eq D, show (∑' p, D p) =
    (∑' k, besselWeighted x k) * (∑' k, besselWeight y k) -
    (∑' k, besselWeight x k) * (∑' k, besselWeighted y k) by
      unfold D
      rw [hs₁.tsum_sub hs₂, ← tsum_mul_tsum_of_summable_norm hxB.norm hyW.norm,
        ← tsum_mul_tsum_of_summable_norm hxW.norm hyB.norm]] at h
  apply (div_lt_div_iff₀ (besselWeight_tsum_pos hy') (besselWeight_tsum_pos hx')).mpr
  linarith

def cramerRate (m : ℝ) : ℝ :=
  sSup {v | ∃ h ≥ 0, v = h * m - Real.log (besselI0 h)}

def circlePhi (γ m : ℝ) : ℝ := γ * Real.log (1 + m^2) - cramerRate m

private theorem besselI0_le_exp (h : ℝ) : besselI0 h ≤ Real.exp (h^2 / 4) := by
  rw [Real.exp_eq_exp_ℝ]
  rw [NormedSpace.exp_eq_tsum_div]
  apply (bessel_series_summable h).tsum_le_tsum _ (Real.summable_pow_div_factorial _)
  intro k
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hk : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  simpa [pow_two] using mul_le_mul_of_nonneg_left hk (show 0 ≤ (k.factorial : ℝ) by positivity)

theorem cramerRate_zero : cramerRate 0 = 0 := by
  unfold cramerRate
  have hm : (0 : ℝ) ∈ {v | ∃ h ≥ 0, v = h * 0 - Real.log (besselI0 h)} :=
    ⟨0, le_rfl, by simp [besselI0_zero]⟩
  have hb : ∀ v ∈ {v | ∃ h ≥ 0, v = h * 0 - Real.log (besselI0 h)}, v ≤ 0 := by
    rintro v ⟨h, _, rfl⟩
    simpa using Real.log_nonneg (besselI0_ge_one h)
  exact le_antisymm (csSup_le ⟨0, hm⟩ hb) (le_csSup ⟨0, hb⟩ hm)

private theorem besselI0_exp_lower_on_arc {m : ℝ} (hm : m < 1) :
    ∃ b : ℝ, ∀ h ≥ 0, h*m - Real.log (besselI0 h) ≤ b := by
  -- The exponential series at a smaller argument is dominated termwise.
  let a : ℝ := max 0 m
  have ha : 0 ≤ a := le_max_left _ _
  have ha' : a < 1 := max_lt (by norm_num) hm
  obtain ⟨r, har, hr⟩ := exists_between ha'
  have hrpos := ha.trans_lt har
  have hrr : 0 < 1-r := by linarith
  refine ⟨-2 * Real.log (1-r), ?_⟩
  intro h hh
  let B := Real.sqrt (besselI0 h)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hb2 : B^2 = besselI0 h := Real.sq_sqrt (by linarith [besselI0_ge_one h])
  have ht (k : ℕ) : (h/2)^k / (k.factorial : ℝ) ≤ B := by
    have htk := (bessel_series_summable h).le_tsum k (fun _ _ => by positivity)
    have he : ((h/2)^k / (k.factorial : ℝ))^2 =
        (h^2/4)^k / (k.factorial : ℝ)^2 := by
      rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, div_pow]
      norm_num
    have hp : 0 ≤ (h/2)^k / (k.factorial : ℝ) := by positivity
    change _ ≤ besselI0 h at htk
    rw [← hb2, ← he] at htk
    nlinarith
  have hex : Real.exp (r*h/2) ≤ B / (1-r) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    change (∑' k : ℕ, (r*h/2)^k / (k.factorial : ℝ)) ≤ B / (1-r)
    have hs := (summable_geometric_of_lt_one hrpos.le hr).mul_left B
    rw [show B / (1-r) = ∑' k : ℕ, B * r^k by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hrpos.le hr]; ring]
    refine (Real.summable_pow_div_factorial _).tsum_le_tsum (fun k => ?_) hs
    rw [show r*h/2 = r*(h/2) by ring, mul_pow, mul_div_assoc, mul_comm B]
    exact mul_le_mul_of_nonneg_left (ht k) (by positivity)
  have he2 : Real.exp (r*h) * (1-r)^2 ≤ besselI0 h := by
    have he := (le_div_iff₀ hrr).mp hex
    have he' : Real.exp (r*h/2) * (1-r) ≥ 0 := by positivity
    calc
      _ = (Real.exp (r*h/2) * (1-r))^2 := by
        rw [mul_pow, pow_two (Real.exp (r*h/2)), ← Real.exp_add]
        congr 2
        ring
      _ ≤ B^2 := by nlinarith
      _ = _ := hb2
  have hl := Real.log_le_log (show 0 < Real.exp (r*h) * (1-r)^2 by positivity) he2
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at hl
  have hm' : m ≤ r := (le_max_right 0 m).trans har.le
  push_cast at hl
  linarith [mul_le_mul_of_nonneg_left hm' hh]

private theorem logBessel_derivative (h : ℝ) :
    HasDerivAt (fun h => Real.log (besselI0 h)) (besselRatio h) h :=
  (besselI0_hasDerivAt h).log (zero_lt_one.trans_le (besselI0_ge_one h)).ne'

open Filter in
theorem besselRatio_tendsto_one : Tendsto besselRatio atTop (nhds 1) := by
  obtain ⟨hzero, hbounds, hmono⟩ := besselRatio_strictMono_range
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨m, ham, hm⟩ := exists_between ha
    obtain ⟨b, hb⟩ := besselI0_exp_lower_on_arc hm
    filter_upwards [eventually_gt_atTop (max 0 (b/(m-a)))] with h hh
    have hh₀ : 0 < h := (le_max_left _ _).trans_lt hh
    have hbig : b < (m-a)*h := by
      have hh' := (div_lt_iff₀ (sub_pos.mpr ham)).mp ((le_max_right _ _).trans_lt hh)
      linarith only [hh']
    obtain ⟨c, hc, hsec⟩ := exists_deriv_eq_slope
      (f := fun h => Real.log (besselI0 h)) hh₀
      (fun y _ => (logBessel_derivative y).continuousAt.continuousWithinAt)
      (fun y _ => (logBessel_derivative y).differentiableAt.differentiableWithinAt)
    rw [(logBessel_derivative c).deriv, besselI0_zero, Real.log_one, sub_zero, sub_zero] at hsec
    have hlog : a < Real.log (besselI0 h) / h := by
      apply (lt_div_iff₀ hh₀).mpr
      linarith only [hbig, hb h hh₀.le]
    exact (hlog.trans_eq hsec.symm).trans
      (hmono (Set.mem_Ici.mpr hc.1.le) (Set.mem_Ici.mpr hh₀.le) hc.2)
  · intro a ha
    exact (eventually_ge_atTop (0 : ℝ)).mono fun h hh => (hbounds h hh).2.trans ha

private theorem besselRatio_series (h : ℝ) :
    besselRatio h = (h/2) * besselSeriesRatio (h^2/4) := by
  unfold besselRatio besselI1 besselI0 besselSeriesRatio
  simp only [besselWeighted, besselWeight, div_div, mul_div_assoc]

theorem bessel_inverse_ratio_strictMono :
    StrictMonoOn (fun h => h / besselRatio h) (Set.Ioi 0) := by
  obtain ⟨hzero, hbounds, hmono⟩ := besselRatio_strictMono_range
  have hpos (h : ℝ) (hh : 0 < h) : 0 < besselRatio h := by
    rw [← hzero]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh.le) hh
  have hg (h : ℝ) (hh : 0 < h) : 0 < besselSeriesRatio (h^2/4) := by
    have hp := hpos h hh
    rw [besselRatio_series] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hanti := bessel_ratio_div_h_strictAnti
    (show x^2/4 ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
    (show y^2/4 ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
    (show x^2/4 < y^2/4 by nlinarith [mul_pos (sub_pos.mpr hxy) (add_pos hx' hy')])
  have hr (h : ℝ) (hh : 0 < h) : h / besselRatio h = 2 / besselSeriesRatio (h^2/4) := by
    rw [besselRatio_series]
    field_simp [hh.ne', (hg h hh).ne']
    ring
  change x / besselRatio x < y / besselRatio y
  rw [hr x hx', hr y hy']
  exact div_lt_div_of_pos_left (by norm_num) (hg y hy') hanti

open Filter in
theorem bessel_inverse_ratio_tendsto_atTop :
    Tendsto (fun h => h / besselRatio h) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_gt_atTop (max 0 r)] with h hh
  have h₀ : 0 < h := (le_max_left _ _).trans_lt hh
  obtain ⟨hz, hb, hm⟩ := besselRatio_strictMono_range
  have hp : 0 < besselRatio h := hz ▸ hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h₀.le) h₀
  refine ((le_max_right _ _).trans hh.le).trans ((le_div_iff₀ hp).mpr ?_)
  nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr (hb h h₀.le).2.le)]

theorem circlePhi_subcritical_unique {γ : ℝ} (hγ : γ ≤ 1) :
    circlePhi γ 0 = 0 ∧ ∀ m ∈ Set.Ioo (0 : ℝ) 1, circlePhi γ m < circlePhi γ 0 := by
  have hz : circlePhi γ 0 = 0 := by simp [circlePhi, cramerRate_zero]
  refine ⟨hz, fun m hm => ?_⟩
  have hrate : m^2 ≤ cramerRate m := by
    obtain ⟨b, hb⟩ := besselI0_exp_lower_on_arc hm.2
    have hs : BddAbove {v | ∃ h ≥ 0, v = h*m - Real.log (besselI0 h)} := by
      refine ⟨b, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      exact hb h hh
    have ht := le_csSup hs (show (2*m)*m - Real.log (besselI0 (2*m)) ∈
      {v | ∃ h ≥ 0, v = h*m - Real.log (besselI0 h)} from ⟨2*m, mul_nonneg (by norm_num) hm.1.le, rfl⟩)
    have hl := Real.log_le_log (show 0 < besselI0 (2*m) by linarith [besselI0_ge_one (2*m)])
      (besselI0_le_exp (2*m))
    rw [Real.log_exp] at hl
    unfold cramerRate
    nlinarith
  have hl := Real.log_lt_sub_one_of_pos (show 0 < 1+m^2 by positivity)
    (show 1+m^2 ≠ 1 by nlinarith [mul_pos hm.1 hm.1])
  have hlog : 0 ≤ Real.log (1+m^2) := Real.log_nonneg (by nlinarith [sq_nonneg m])
  have hmul := mul_le_mul_of_nonneg_right hγ hlog
  rw [hz, circlePhi]
  linarith

open Set Filter

private theorem besselRatio_hasDeriv (h : ℝ) :
    HasDerivAt besselRatio (deriv besselRatio h) h := by
  apply DifferentiableAt.hasDerivAt
  rw [show besselRatio = fun h => circleMoment 1 h / circleMoment 0 h from
    funext besselRatio_eq_moments]
  exact ((circleMoment_derivative 1 h).div (circleMoment_derivative 0 h)
    (circleMoment_zero_pos h).ne').differentiableAt

private theorem besselRatio_deriv_zero : HasDerivAt besselRatio (1/2) 0 := by
  have hd := (circleMoment_derivative 1 0).div (circleMoment_derivative 0 0)
    (circleMoment_zero_pos 0).ne'
  have h0 : circleMoment 0 0 = 2*Real.pi := by simp [circleMoment]
  have h1 : circleMoment 1 0 = 0 := by simp [circleMoment, integral_cos, Real.sin_two_pi]
  have h2 : circleMoment 2 0 = Real.pi := by
    simp [circleMoment, integral_cos_sq, Real.sin_two_pi]
  rw [show besselRatio = fun h => circleMoment 1 h / circleMoment 0 h from
    funext besselRatio_eq_moments]
  norm_num only [Nat.reduceAdd, h0, h1, h2, zero_mul, sub_zero] at hd
  convert hd using 1
  field_simp [Real.pi_ne_zero]
  ring

theorem bessel_inverse_ratio_tendsto_two :
    Tendsto (fun h => h / besselRatio h) (nhdsWithin 0 (Ioi 0)) (nhds 2) := by
  have h := besselRatio_deriv_zero.tendsto_slope_zero_right
  have he : Tendsto (fun h => besselRatio h / h) (nhdsWithin 0 (Ioi 0)) (nhds (1/2)) := by
    simpa [besselRatio_strictMono_range.1, div_eq_mul_inv, mul_comm] using h
  have hh := he.inv₀ (by norm_num : (1/2 : ℝ) ≠ 0)
  simpa [inv_div] using hh

private def phaseCoupling (h : ℝ) : ℝ :=
  (h / besselRatio h) * (1 + besselRatio h ^ 2) / 2

private theorem besselRatio_pos {h : ℝ} (hh : 0 < h) : 0 < besselRatio h := by
  obtain ⟨h0, _, hs⟩ := besselRatio_strictMono_range
  rw [← h0]
  exact hs (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh.le) hh

private theorem phaseCoupling_strictMono : StrictMonoOn phaseCoupling (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have ha := bessel_inverse_ratio_strictMono hx hy hxy
  have hb := besselRatio_strictMono_range.2.2 (mem_Ici.mpr hx'.le) (mem_Ici.mpr hy'.le) hxy
  have hc : 1 + besselRatio x^2 ≤ 1 + besselRatio y^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (add_nonneg (besselRatio_pos hx').le (besselRatio_pos hy').le)]
  unfold phaseCoupling
  exact div_lt_div_of_pos_right (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ha hc
    (div_nonneg hx'.le (besselRatio_pos hx').le) (by positivity)) (by norm_num)

private theorem phaseCoupling_continuous : ContinuousOn phaseCoupling (Ioi 0) := by
  intro h hh
  exact (((continuousAt_id.div (besselRatio_hasDeriv h).continuousAt
    (besselRatio_pos hh).ne').mul (continuousAt_const.add
      ((besselRatio_hasDeriv h).continuousAt.pow 2))).div_const 2).continuousWithinAt

private theorem phaseCoupling_tendsto_one :
    Tendsto phaseCoupling (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have h : Tendsto besselRatio (nhdsWithin 0 (Ioi 0)) (nhds (besselRatio 0)) :=
    (besselRatio_hasDeriv 0).continuousAt.continuousWithinAt
  rw [besselRatio_strictMono_range.1] at h
  simpa [phaseCoupling] using
    (bessel_inverse_ratio_tendsto_two.mul ((h.pow 2).const_add 1)).div_const 2

private theorem phaseCoupling_tendsto_infty : Tendsto phaseCoupling atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_atTop.1 bessel_inverse_ratio_tendsto_atTop) (2*r)] with h hp hr
  have hn : 0 ≤ h / besselRatio h := div_nonneg hp.le (besselRatio_pos hp).le
  unfold phaseCoupling
  nlinarith [mul_nonneg hn (sq_nonneg (besselRatio h))]

private theorem cramerRate_at_besselRatio {h : ℝ} (hh : 0 ≤ h) :
    cramerRate (besselRatio h) = h * besselRatio h - Real.log (besselI0 h) := by
  let f (t : ℝ) := t * besselRatio h - Real.log (besselI0 t)
  have hd (t : ℝ) : HasDerivAt f (besselRatio h - besselRatio t) t := by
    simpa [f] using ((hasDerivAt_id t).mul_const (besselRatio h)).sub (logBessel_derivative t)
  have hmono := besselRatio_strictMono_range.2.2
  have hmax (t : ℝ) (ht : 0 ≤ t) : f t ≤ f h := by
    rcases le_total t h with hle | hge
    · apply (monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt) ?_) ⟨ht, hle⟩ ⟨hh, le_rfl⟩ hle
      intro s hs
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      exact sub_nonneg.mpr (hmono.monotoneOn (mem_Ici.mpr hs.1.le) (mem_Ici.mpr hh) hs.2.le)
    · apply (antitoneOn_of_deriv_nonpos (convex_Ici h)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt) ?_) (mem_Ici.mpr le_rfl)
          (mem_Ici.mpr hge) hge
      intro s hs
      rw [interior_Ici] at hs
      rw [(hd s).deriv]
      exact sub_nonpos.mpr (hmono.monotoneOn (mem_Ici.mpr hh)
        (mem_Ici.mpr (hh.trans hs.le)) hs.le)
  have hmem : f h ∈ {v | ∃ t ≥ 0, v = f t} := ⟨h, hh, rfl⟩
  have hub : ∀ a ∈ {v | ∃ t ≥ 0, v = f t}, a ≤ f h := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmax t ht
  exact le_antisymm (csSup_le ⟨f h, hmem⟩ hub) (le_csSup ⟨f h, hub⟩ hmem)

private theorem besselRatio_surjective_Ico {m : ℝ} (hm : m ∈ Ico 0 1) :
    ∃ h ≥ 0, besselRatio h = m := by
  have hh : ∀ᶠ h in atTop, m < besselRatio h :=
    (tendsto_order.mp besselRatio_tendsto_one).1 m hm.2
  obtain ⟨h, hm', hh'⟩ := (hh.and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hh'
    (fun y _ => (besselRatio_hasDeriv y).continuousAt.continuousWithinAt)
    (show m ∈ Icc (besselRatio 0) (besselRatio h) by
      rw [besselRatio_strictMono_range.1]; exact ⟨hm.1, hm'.le⟩)
  exact ⟨x, hx.1, he⟩

theorem configuration_space_global_phase_transition (γ : ℝ) :
    (γ ≤ 1 → ∀ m ∈ Ico (0 : ℝ) 1, m ≠ 0 → circlePhi γ m < circlePhi γ 0) ∧
    (1 < γ → ∃! h : ℝ, 0 < h ∧
      h / besselRatio h = 2*γ / (1 + besselRatio h^2) ∧
      besselRatio h ∈ Ioo (0 : ℝ) 1 ∧ 0 < circlePhi γ (besselRatio h) ∧
      ∀ m ∈ Ico (0 : ℝ) 1, m ≠ besselRatio h → circlePhi γ m < circlePhi γ (besselRatio h)) := by
  refine ⟨fun h m hm hne => (circlePhi_subcritical_unique h).2 m ⟨lt_of_le_of_ne hm.1 hne.symm, hm.2⟩,
    fun hγ => ?_⟩
  have hlow : ∀ᶠ h in nhdsWithin 0 (Ioi 0), phaseCoupling h < γ :=
    (tendsto_order.mp phaseCoupling_tendsto_one).2 γ hγ
  obtain ⟨a, ha, ha'⟩ := (hlow.and self_mem_nhdsWithin).exists
  have ha₀ : 0 < a := ha'
  obtain ⟨b, hb, hb'⟩ :=
    (((tendsto_atTop.1 phaseCoupling_tendsto_infty) γ).and (eventually_ge_atTop a)).exists
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc hb'
    (phaseCoupling_continuous.mono (fun x hx => ha₀.trans_le hx.1))
    (show γ ∈ Icc (phaseCoupling a) (phaseCoupling b) from ⟨ha.le, hb⟩)
  have hp : 0 < h := ha₀.trans_le hh.1
  have hsol (t : ℝ) : phaseCoupling t = γ ↔
      t / besselRatio t = 2*γ / (1+besselRatio t^2) := by
    unfold phaseCoupling
    rw [div_eq_iff (by norm_num), eq_div_iff (by positivity : 1+besselRatio t^2 ≠ 0)]
    constructor <;> intro hx <;> linarith only [hx]
  let F (x : ℝ) := γ * Real.log (1 + besselRatio x^2) -
    (x * besselRatio x - Real.log (besselI0 x))
  have hF (x : ℝ) : HasDerivAt F
      (deriv besselRatio x * (2*γ*besselRatio x/(1+besselRatio x^2) - x)) x := by
    have hi := (((besselRatio_hasDeriv x).pow 2).const_add 1).log
      (show 1 + besselRatio x^2 ≠ 0 by positivity)
    convert (hi.const_mul γ).sub
      (((hasDerivAt_id x).mul (besselRatio_hasDeriv x)).sub (logBessel_derivative x)) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id, one_mul]
    ring
  have hsign (x : ℝ) (hx : 0 < x) :
      (0 < 2*γ*besselRatio x/(1+besselRatio x^2) - x ↔ phaseCoupling x < γ) ∧
      (2*γ*besselRatio x/(1+besselRatio x^2) - x < 0 ↔ γ < phaseCoupling x) := by
    have hb := besselRatio_pos hx
    have hd : 0 < 1+besselRatio x^2 := by positivity
    unfold phaseCoupling
    rw [sub_pos, sub_neg, lt_div_iff₀ hd, div_lt_iff₀ hd,
      div_lt_iff₀ (by norm_num : (0:ℝ) < 2), lt_div_iff₀ (by norm_num : (0:ℝ) < 2),
      div_mul_eq_mul_div, div_lt_iff₀ hb, lt_div_iff₀ hb]
    constructor <;> constructor <;> intro hh <;> linarith only [hh]
  have hinc : StrictMonoOn F (Icc 0 h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 h)
      (fun x _ => (hF x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hF x).deriv]
    have hl := phaseCoupling_strictMono hx.1 hp hx.2
    exact mul_pos (besselRatio_positive_derivative x) ((hsign x hx.1).1.mpr (hl.trans_eq he))
  have hdec : StrictAntiOn F (Ici h) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici h)
      (fun x _ => (hF x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(hF x).deriv]
    have hl := phaseCoupling_strictMono hp (hp.trans hx) hx
    exact mul_neg_of_pos_of_neg (besselRatio_positive_derivative x)
      ((hsign x (hp.trans hx)).2.mpr (he ▸ hl))
  have hsame (x : ℝ) (hx : 0 ≤ x) : circlePhi γ (besselRatio x) = F x := by
    rw [circlePhi, cramerRate_at_besselRatio hx]
  have hzero : F 0 = 0 := by simp [F, besselRatio_strictMono_range.1, besselI0_zero]
  refine ⟨h, ⟨hp, (hsol h).mp he, ⟨besselRatio_pos hp,
    (besselRatio_strictMono_range.2.1 h hp.le).2⟩, ?_, ?_⟩, ?_⟩
  · rw [hsame h hp.le, ← hzero]
    exact hinc ⟨le_rfl, hp.le⟩ ⟨hp.le, le_rfl⟩ hp
  · intro m hm hne
    obtain ⟨x, hx, rfl⟩ := besselRatio_surjective_Ico hm
    rw [hsame x hx, hsame h hp.le]
    rcases lt_or_gt_of_ne (fun he => hne (congrArg besselRatio he)) with hlt | hgt
    · exact hinc ⟨hx, hlt.le⟩ ⟨hp.le, le_rfl⟩ hlt
    · exact hdec (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
  · intro x hx
    exact phaseCoupling_strictMono.injOn hx.1 hp (((hsol x).mpr hx.2.1).trans he.symm)

private theorem rightPowerSeries_slope (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hcs : Summable c) :
    Tendsto (fun x : ℝ => ((∑' k, x^k*c k) - c 0)/x)
      (nhdsWithin 0 (Ioi 0)) (nhds (c 1)) := by
  have htail : Summable (fun k => c (k+2)) := (summable_nat_add_iff 2).mpr hcs
  let B := ∑' k, c (k+2)
  have hr (x : ℝ) (hx : x ∈ Ioo 0 1) :
      c 1 ≤ ((∑' k, x^k*c k) - c 0)/x ∧
      ((∑' k, x^k*c k) - c 0)/x ≤ c 1 + x*B := by
    have hterm (k : ℕ) : 0 ≤ x^k*c k := mul_nonneg (pow_nonneg hx.1.le _) (hc k)
    have hle (k : ℕ) : x^k*c k ≤ c k :=
      mul_le_of_le_one_left (hc k) (pow_le_one₀ hx.1.le hx.2.le)
    have hs := Summable.of_nonneg_of_le hterm hle hcs
    have hs₁ := (summable_nat_add_iff 1).mpr hs
    have he : ((∑' k, x^k*c k) - c 0)/x = c 1 + x * ∑' k, x^k*c (k+2) := by
      rw [hs.tsum_eq_zero_add, hs₁.tsum_eq_zero_add]
      simp only [zero_add, pow_zero, one_mul, pow_one]
      have heq (k : ℕ) : x^(k+1+1)*c (k+1+1) = x^2 * (x^k*c (k+2)) := by
        rw [show k+1+1 = k+2 by omega, pow_add]
        ring
      simp_rw [heq, tsum_mul_left]
      field_simp [hx.1.ne']
      ring
    rw [he]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hx.1.le
      (tsum_nonneg fun k => mul_nonneg (pow_nonneg hx.1.le _) (hc (k+2)))),
      add_le_add_left (mul_le_mul_of_nonneg_left
        ((Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hx.1.le _) (hc (k+2)))
          (fun k => mul_le_of_le_one_left (hc (k+2)) (pow_le_one₀ hx.1.le hx.2.le))
          htail).tsum_le_tsum
          (fun k => mul_le_of_le_one_left (hc (k+2)) (pow_le_one₀ hx.1.le hx.2.le))
          htail) hx.1.le) _⟩
  have ht : Tendsto (fun x : ℝ => c 1 + x*B) (nhdsWithin 0 (Ioi 0)) (nhds (c 1)) := by
    have hi : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      continuousWithinAt_id
    simpa using (hi.mul_const B).const_add (c 1)
  have hn : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x ∈ Ioo 0 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hn.mono fun x hx => (hr x hx).1) (hn.mono fun x hx => (hr x hx).2)

private theorem seriesRatio_near_zero :
    Tendsto besselSeriesRatio (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
    Tendsto (fun x => (1 - besselSeriesRatio x)/x)
      (nhdsWithin 0 (Ioi 0)) (nhds (1/2)) := by
  let S (x : ℝ) := ∑' k, besselWeight x k
  let U (x : ℝ) := ∑' k, besselWeighted x k
  have hs_c : Summable (fun k : ℕ => ((k.factorial : ℝ)^2)⁻¹) := by
    have h := besselWeight_summable (show 0 ≤ (1 : ℝ) by norm_num)
    unfold besselWeight at h
    simpa [div_eq_mul_inv] using h
  have hu_c : Summable (fun k : ℕ => ((k.factorial : ℝ)^2)⁻¹ * (((k+1 : ℕ) : ℝ))⁻¹) := by
    have h := besselWeighted_summable (show 0 ≤ (1 : ℝ) by norm_num)
    unfold besselWeighted besselWeight at h
    simpa [div_eq_mul_inv] using h
  have hs : Tendsto (fun x => (S x - 1)/x) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simpa [S, besselWeight, div_eq_mul_inv, mul_assoc] using
      rightPowerSeries_slope _ (fun _ => by positivity) hs_c
  have hu : Tendsto (fun x => (U x - 1)/x) (nhdsWithin 0 (Ioi 0)) (nhds (1/2)) := by
    simpa [U, besselWeighted, besselWeight, div_eq_mul_inv, mul_assoc] using
      rightPowerSeries_slope _ (fun _ => by positivity) hu_c
  have hid : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    continuousWithinAt_id
  have hpos : ∀ᶠ x in nhdsWithin 0 (Ioi 0), (0 : ℝ) < x := self_mem_nhdsWithin
  have hS : Tendsto S (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h := (hs.mul hid).const_add 1
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hpos] with x hx
    field_simp [hx.ne']
  have hU : Tendsto U (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h := (hu.mul hid).const_add 1
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hpos] with x hx
    field_simp [hx.ne']
  refine ⟨by simpa [besselSeriesRatio, S, U] using hU.div hS one_ne_zero, ?_⟩
  have h := (hs.sub hu).div hS one_ne_zero
  norm_num at h
  apply h.congr'
  filter_upwards [hpos] with x hx
  change ((S x - 1)/x - (U x - 1)/x)/S x = (1-U x/S x)/x
  have hne : S x ≠ 0 := (besselWeight_tsum_pos hx.le).ne'
  rw [← sub_div, sub_sub_sub_cancel_right, div_div, mul_comm x, ← div_div,
    sub_div, div_self hne]

def criticalField (γ : ℝ) : ℝ :=
  if hγ : 1 < γ then ((configuration_space_global_phase_transition γ).2 hγ).exists.choose else 0

def criticalOrderParameter (γ : ℝ) : ℝ := besselRatio (criticalField γ)

private theorem criticalField_spec {γ : ℝ} (hγ : 1 < γ) :
    0 < criticalField γ ∧ phaseCoupling (criticalField γ) = γ := by
  unfold criticalField
  rw [dif_pos hγ]
  obtain ⟨hp, hroot, _⟩ := ((configuration_space_global_phase_transition γ).2 hγ).exists.choose_spec
  refine ⟨hp, ?_⟩
  unfold phaseCoupling
  rw [hroot]
  field_simp

private theorem criticalField_tendsto_zero :
    Tendsto criticalField (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
  have hpos : ∀ᶠ γ in nhdsWithin (1 : ℝ) (Ioi 1), 1 < γ := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact hpos.mono fun γ hγ => ha.trans (criticalField_spec hγ).1
  · intro a ha
    have hb : 1 < phaseCoupling a := by
      have hm : 1 ≤ phaseCoupling (a/2) := by
        apply le_of_tendsto phaseCoupling_tendsto_one
        have hh : ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0), h ∈ Ioo 0 (a/2) :=
          Ioo_mem_nhdsGT (by positivity)
        exact hh.mono fun h hh =>
          (phaseCoupling_strictMono hh.1 (by positivity : 0 < a/2) hh.2).le
      exact hm.trans_lt (phaseCoupling_strictMono (by positivity : 0 < a/2) ha (by linarith))
    have hnear : ∀ᶠ γ in nhdsWithin (1 : ℝ) (Ioi 1), γ < phaseCoupling a :=
      nhdsWithin_le_nhds (Iio_mem_nhds hb)
    filter_upwards [hpos, hnear] with γ hγ hγ'
    obtain ⟨hf, hf'⟩ := criticalField_spec hγ
    apply lt_of_not_ge
    intro hge
    have hh := phaseCoupling_strictMono.monotoneOn ha hf hge
    exact (not_le_of_gt hγ') (hf' ▸ hh)

theorem critical_order_parameter_asymptotic :
    Tendsto (fun γ => criticalOrderParameter γ / Real.sqrt (γ - 1))
      (nhdsWithin 1 (Ioi 1)) (nhds (Real.sqrt (2/3))) := by
  let x (γ : ℝ) := criticalField γ ^ 2 / 4
  have hpos : ∀ᶠ γ in nhdsWithin (1 : ℝ) (Ioi 1), 1 < γ := self_mem_nhdsWithin
  have hx : Tendsto x (nhdsWithin 1 (Ioi 1)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun γ hγ => ?_⟩
    · simpa [x] using (criticalField_tendsto_zero.pow 2).div_const 4
    · exact div_pos (sq_pos_of_pos (criticalField_spec hγ).1) (by norm_num)
  let G (γ : ℝ) := besselSeriesRatio (x γ)
  have hg : Tendsto G (nhdsWithin 1 (Ioi 1)) (nhds 1) := seriesRatio_near_zero.1.comp hx
  have hratio : Tendsto (fun γ => (γ-1)/x γ) (nhdsWithin 1 (Ioi 1)) (nhds (3/2)) := by
    have hh := (((seriesRatio_near_zero.2.comp hx).div hg one_ne_zero).add hg)
    norm_num at hh
    apply hh.congr'
    filter_upwards [hpos] with γ hγ
    obtain ⟨hf, he⟩ := criticalField_spec hγ
    have hx' : 0 < x γ := div_pos (sq_pos_of_pos hf) (by norm_num)
    have hB : besselRatio (criticalField γ) = (criticalField γ/2)*G γ :=
      besselRatio_series _
    have hG : 0 < G γ := by
      have hh := besselRatio_pos hf
      rw [hB] at hh
      exact pos_of_mul_pos_right hh (by positivity)
    have hcouple : γ = 1/G γ + x γ * G γ := by
      calc
        γ = phaseCoupling (criticalField γ) := he.symm
        _ = _ := by
          rw [phaseCoupling, hB]
          dsimp [x]
          field_simp [hf.ne', hG.ne']
          ring
    change ((1-G γ)/x γ)/G γ + G γ = _
    rw [show γ-1 = 1/G γ + x γ * G γ - 1 by linarith only [hcouple]]
    field_simp [hx'.ne', hG.ne']
    ring
  have hlim := hg.div hratio.sqrt
    (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3/2)).ne'
  have hsqrt : (1 : ℝ) / Real.sqrt (3/2) = Real.sqrt (2/3) := by
    rw [one_div, ← Real.sqrt_inv]
    norm_num
  rw [hsqrt] at hlim
  apply hlim.congr'
  filter_upwards [hpos] with γ hγ
  have hf := (criticalField_spec hγ).1
  have hx' : 0 < x γ := div_pos (sq_pos_of_pos hf) (by norm_num)
  have he : Real.sqrt (x γ) = criticalField γ/2 := by
    dsimp [x]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hf.le]
    norm_num
  change G γ / Real.sqrt ((γ-1)/x γ) =
    besselRatio (criticalField γ) / Real.sqrt (γ-1)
  rw [Real.sqrt_div (sub_nonneg.mpr hγ.le), besselRatio_series, he]
  change G γ / (Real.sqrt (γ-1) / (criticalField γ/2)) =
    (criticalField γ/2) * G γ / Real.sqrt (γ-1)
  rw [div_div_eq_mul_div, mul_comm (G γ)]

def compatibilityOperator {X : Type*} [Fintype X]
    (K : X → X → ℝ) (μ f : X → ℝ) (x : X) : ℝ :=
  ∑ y, K x y * μ y * f y

theorem exchangeable_constant_kernel_no_multiscale {X : Type*} [Fintype X] [DecidableEq X]
    (a b : ℝ) (f : X → ℝ) (hf : ∑ y, f y = 0) (x : X) :
    compatibilityOperator (fun x y => if x = y then a else b)
      (fun _ => 1 / (Fintype.card X : ℝ)) f x =
        ((a - b) / (Fintype.card X : ℝ)) * f x := by
  classical
  unfold compatibilityOperator
  calc
    _ = ∑ y, ((if x = y then (a-b) / (Fintype.card X : ℝ) * f y else 0) +
        (b / (Fintype.card X : ℝ)) * f y) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : x = y <;> simp only [h, if_true, if_false, zero_add] <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hf, mul_zero, add_zero]
      simp [Finset.sum_ite_eq]

def configCompatibility {X : Type*} [Fintype X] (K : X → X → ℝ) (ρ : X → ℝ) : ℝ :=
  ∑ x, ∑ y, K x y * ρ x * ρ y

def configFreeEnergy {X : Type*} [Fintype X]
    (γ : ℝ) (K : X → X → ℝ) (μ ρ : X → ℝ) : ℝ :=
  γ * Real.log (configCompatibility K ρ) - finiteKL ρ μ

section Variation

variable {X : Type*} [Fintype X]

def perturbDensity (μ f : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  μ x * (1 + t * f x)

def weightedQuadratic (K : X → X → ℝ) (μ f : X → ℝ) : ℝ :=
  ∑ x, μ x * f x * compatibilityOperator K μ f x

def weightedNormSq (μ f : X → ℝ) : ℝ := ∑ x, μ x * (f x)^2

private theorem compatibility_perturbation (K : X → X → ℝ) (μ f : X → ℝ)
    (p t : ℝ) (hs : ∀ x y, K x y = K y x)
    (hr : ∀ x, ∑ y, K x y * μ y = p)
    (hm : ∑ x, μ x = 1) (hf : ∑ x, μ x * f x = 0) :
    configCompatibility K (perturbDensity μ f t) = p + t^2 * weightedQuadratic K μ f := by
  have hrow (g : X → ℝ) : (∑ x, ∑ y, (μ x * g x) * (K x y * μ y)) =
      p * ∑ x, μ x * g x := by
    simp_rw [← Finset.mul_sum, hr, mul_comm _ p, ← Finset.mul_sum]
  have hswap : (∑ x, ∑ y, (μ y * f y) * (K x y * μ x)) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [fun x y => hs y x]
    rw [hrow, hf, mul_zero]
  have hbase : (∑ x, ∑ y, (μ x * (1 : ℝ)) * (K x y * μ y)) = p := by
    rw [hrow]
    simp [hm]
  have hlin := hrow f
  rw [hf, mul_zero] at hlin
  have hq : (∑ x, ∑ y, μ x * f x * (K x y * μ y * f y)) = weightedQuadratic K μ f := by
    simp [weightedQuadratic, compatibilityOperator, Finset.mul_sum]
  calc
    _ = ∑ x, ∑ y, ((μ x * (1 : ℝ)) * (K x y * μ y) +
      t * ((μ x * f x) * (K x y * μ y)) + t * ((μ y * f y) * (K x y * μ x)) +
      t^2 * (μ x * f x * (K x y * μ y * f y))) := by
      unfold configCompatibility perturbDensity
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
      simp only [← Finset.mul_sum] at hbase hlin hq
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hbase, hlin, hswap, hq,
        mul_zero, add_zero]

private theorem perturb_derivatives (γ p : ℝ) (K : X → X → ℝ) (μ f : X → ℝ)
    (hp : 0 < p) (hμ : ∀ x, 0 < μ x) (hs : ∀ x y, K x y = K y x)
    (hr : ∀ x, ∑ y, K x y * μ y = p)
    (hm : ∑ x, μ x = 1) (hf : ∑ x, μ x * f x = 0) :
    let F (t : ℝ) := configFreeEnergy γ K μ (perturbDensity μ f t)
    HasDerivAt F 0 0 ∧
      HasDerivAt (deriv F)
        ((2 * γ / p) * weightedQuadratic K μ f - weightedNormSq μ f) 0 := by
  let Q := weightedQuadratic K μ f
  let F (t : ℝ) := configFreeEnergy γ K μ (perturbDensity μ f t)
  let P (t : ℝ) := p + t^2 * Q
  let L (x : X) (t : ℝ) := 1 + t * f x
  have hP (t : ℝ) : HasDerivAt P (2*t*Q) t := by
    convert (((hasDerivAt_id t).pow 2).mul_const Q).const_add p using 1
    simp
  have hL (x : X) (t : ℝ) : HasDerivAt (L x) (f x) t := by
    simpa [L] using ((hasDerivAt_id t).mul_const (f x)).const_add 1
  have hPpos : ∀ᶠ t in nhds (0 : ℝ), 0 < P t :=
    (hP 0).continuousAt.eventually (lt_mem_nhds (by simpa [P] using hp))
  have hLpos : ∀ᶠ t in nhds (0 : ℝ), ∀ x, 0 < L x t :=
    Filter.eventually_all.mpr fun x =>
      (hL x 0).continuousAt.eventually (lt_mem_nhds (by simp [L]))
  have hF : F =ᶠ[nhds 0] fun t => γ * Real.log (P t) -
      ∑ x, μ x * (L x t * Real.log (L x t)) := by
    filter_upwards [hLpos] with t ht
    unfold F configFreeEnergy finiteKL
    rw [compatibility_perturbation K μ f p t hs hr hm hf]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    change μ x * L x t * (Real.log (μ x * L x t) - Real.log (μ x)) = _
    rw [Real.log_mul (hμ x).ne' (ht x).ne']
    ring
  let D (t : ℝ) := γ * (2*t*Q / P t) -
    ∑ x, (μ x * f x) * (1 + Real.log (L x t))
  have hD (t : ℝ) (ht : 0 < P t) (hlt : ∀ x, 0 < L x t) :
      HasDerivAt (fun t => γ * Real.log (P t) -
        ∑ x, μ x * (L x t * Real.log (L x t))) (D t) t := by
    apply ((hP t).log ht.ne').const_mul γ |>.sub
    apply HasDerivAt.sum
    intro x _
    convert ((hL x t).mul ((hL x t).log (hlt x).ne')).const_mul (μ x) using 1
    field_simp [(hlt x).ne']
    ring
  have hd : HasDerivAt F 0 0 := by
    have h0 : D 0 = 0 := by simp [D, L, hf]
    simpa only [h0] using (hD 0 (by simpa [P] using hp) (fun x => by simp [L])).congr_of_eventuallyEq hF
  refine ⟨hd, ?_⟩
  have he : deriv F =ᶠ[nhds 0] D := by
    filter_upwards [hPpos, hLpos, hF.eventuallyEq_nhds] with t ht ht' he
    exact ((hD t ht ht').congr_of_eventuallyEq he).deriv
  have ht := (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const Q).div
    (hP 0) (show P 0 ≠ 0 by simpa [P] using hp.ne')
  have hterm (x : X) : HasDerivAt (fun t => (μ x * f x) * (1 + Real.log (L x t)))
      (μ x * (f x)^2) 0 := by
    convert (((hL x 0).log (by simp [L])).const_add 1).const_mul (μ x * f x) using 1
    simp [L, pow_two, mul_assoc]
  convert ((ht.const_mul γ).sub (HasDerivAt.sum (u := Finset.univ) fun x _ =>
    hterm x)).congr_of_eventuallyEq he using 1
  simp only [id, mul_zero, zero_mul, sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add,
    P, weightedNormSq]
  field_simp
  ring

theorem uniform_is_stationary (γ p : ℝ) (K : X → X → ℝ) (μ f : X → ℝ)
    (hp : 0 < p) (hμ : ∀ x, 0 < μ x) (hs : ∀ x y, K x y = K y x)
    (hr : ∀ x, ∑ y, K x y * μ y = p)
    (hm : ∑ x, μ x = 1) (hf : ∑ x, μ x * f x = 0) :
    HasDerivAt (fun t => configFreeEnergy γ K μ (perturbDensity μ f t)) 0 0 :=
  (perturb_derivatives γ p K μ f hp hμ hs hr hm hf).1

theorem general_variational_second_variation (γ p : ℝ) (K : X → X → ℝ) (μ f : X → ℝ)
    (hp : 0 < p) (hμ : ∀ x, 0 < μ x) (hs : ∀ x y, K x y = K y x)
    (hr : ∀ x, ∑ y, K x y * μ y = p)
    (hm : ∑ x, μ x = 1) (hf : ∑ x, μ x * f x = 0) :
    HasDerivAt (deriv fun t => configFreeEnergy γ K μ (perturbDensity μ f t))
      ((2 * γ / p) * weightedQuadratic K μ f - weightedNormSq μ f) 0 :=
  (perturb_derivatives γ p K μ f hp hμ hs hr hm hf).2

end Variation

/-- Sign of the second variation under a sharp Rayleigh bound on the
zero-mean subspace. The coupling is nonnegative. -/
theorem spectral_instability_threshold {X : Type*} [Fintype X]
    (γ p lam : ℝ) (K : X → X → ℝ) (μ : X → ℝ)
    (hγ : 0 ≤ γ) (hp : 0 < p) (hlam : 0 < lam) (hμ : ∀ x, 0 < μ x)
    (hs : ∀ x y, K x y = K y x) (hr : ∀ x, ∑ y, K x y * μ y = p)
    (hm : ∑ x, μ x = 1)
    (hRay : ∀ f : X → ℝ, (∑ x, μ x * f x = 0) →
      weightedQuadratic K μ f ≤ lam * weightedNormSq μ f)
    (g : X → ℝ) (hg₀ : ∑ x, μ x * g x = 0) (hg : g ≠ 0)
    (heg : ∀ x, compatibilityOperator K μ g x = lam * g x) :
    (γ < p/(2*lam) → ∀ f : X → ℝ, (∑ x, μ x * f x = 0) → f ≠ 0 →
      deriv (deriv fun t => configFreeEnergy γ K μ (perturbDensity μ f t)) 0 < 0) ∧
    (p/(2*lam) < γ →
      0 < deriv (deriv fun t => configFreeEnergy γ K μ (perturbDensity μ g t)) 0) := by
  classical
  have hnorm (f : X → ℝ) (hf : f ≠ 0) : 0 < weightedNormSq μ f := by
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (funext h)
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hμ y).le (sq_nonneg _))
      ⟨x, Finset.mem_univ x, mul_pos (hμ x) (sq_pos_of_ne_zero hx)⟩
  have hfac : 0 ≤ 2*γ/p := by positivity
  have htwo : 0 < 2*lam := by positivity
  refine ⟨fun h f hf hne => ?_, fun h => ?_⟩
  · rw [(general_variational_second_variation γ p K μ f hp hμ hs hr hm hf).deriv]
    have hcoef : 2*γ/p * lam < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hp]
      linarith only [(lt_div_iff₀ htwo).mp h]
    have hbound := mul_le_mul_of_nonneg_left (hRay f hf) hfac
    have hstrict := mul_lt_mul_of_pos_right hcoef (hnorm f hne)
    nlinarith
  · rw [(general_variational_second_variation γ p K μ g hp hμ hs hr hm hg₀).deriv]
    have hcoef : 1 < 2*γ/p * lam := by
      rw [div_mul_eq_mul_div, one_lt_div hp]
      linarith only [(div_lt_iff₀ htwo).mp h]
    have he : weightedQuadratic K μ g = lam * weightedNormSq μ g := by
      simp only [weightedQuadratic, weightedNormSq, heg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [he, ← mul_assoc]
    simpa [sub_pos] using mul_lt_mul_of_pos_right hcoef (hnorm g hg)

private theorem strict_local_max_of_negative_second {F : ℝ → ℝ} {a : ℝ}
    (hd : deriv F 0 = 0) (hdd : HasDerivAt (deriv F) a 0) (ha : a < 0)
    (hdiff : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ F t) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), F t < F 0 := by
  have hlim : Tendsto (fun t => deriv F t / t) (nhdsWithin 0 ({0}ᶜ)) (nhds a) := by
    simpa [hd, div_eq_mul_inv, mul_comm] using hdd.tendsto_slope_zero
  have hh := eventually_nhdsWithin_iff.mp (hlim (Iio_mem_nhds ha))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hh.and hdiff)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht hne
  have ht' : |t| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hne' : t ≠ 0 := hne
  have hnear (u : ℝ) (hu : |u| ≤ |t|) := hball u
    (by simpa [Metric.mem_ball, Real.dist_eq] using hu.trans_lt ht')
  rcases lt_or_gt_of_ne hne' with hneg | hpos
  · have hn (u : ℝ) (hu : u ∈ Icc t 0) : |u| ≤ |t| := by
      rw [abs_of_nonpos hu.2, abs_of_neg hneg]
      linarith [hu.1]
    obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope (f := F) hneg
      (fun u hu => (hnear u (hn u hu)).2.continuousAt.continuousWithinAt)
      (fun u hu => (hnear u (hn u ⟨hu.1.le, hu.2.le⟩)).2.differentiableWithinAt)
    have huval := (hnear u (hn u ⟨hu.1.le, hu.2.le⟩)).1 hu.2.ne
    have huval' : deriv F u / u < 0 := huval
    have hder : 0 < deriv F u := by
      by_contra! hn
      exact (not_lt_of_ge (div_nonneg_of_nonpos hn hu.2.le)) huval'
    rw [he] at hder
    exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hneg)).mp hder)
  · have hn (u : ℝ) (hu : u ∈ Icc 0 t) : |u| ≤ |t| := by
      rw [abs_of_nonneg hu.1, abs_of_pos hpos]
      exact hu.2
    obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope (f := F) hpos
      (fun u hu => (hnear u (hn u hu)).2.continuousAt.continuousWithinAt)
      (fun u hu => (hnear u (hn u ⟨hu.1.le, hu.2.le⟩)).2.differentiableWithinAt)
    have huval := (hnear u (hn u ⟨hu.1.le, hu.2.le⟩)).1 hu.1.ne'
    have huval' : deriv F u / u < 0 := huval
    have hder : deriv F u < 0 := by
      have h := (div_lt_iff₀ hu.1).mp huval'
      simpa using h
    rw [he] at hder
    exact sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr hpos)).mp hder)

private theorem configPerturbation_locally_differentiable {X : Type*} [Fintype X]
    (γ p : ℝ) (K : X → X → ℝ) (μ f : X → ℝ)
    (hp : 0 < p) (hμ : ∀ x, 0 < μ x) (hs : ∀ x y, K x y = K y x)
    (hr : ∀ x, ∑ y, K x y * μ y = p)
    (hm : ∑ x, μ x = 1) (hf : ∑ x, μ x * f x = 0) :
    ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ
      (fun t => configFreeEnergy γ K μ (perturbDensity μ f t)) t := by
  have he (t : ℝ) : configCompatibility K (perturbDensity μ f t) =
      p + t^2 * weightedQuadratic K μ f :=
    compatibility_perturbation K μ f p t hs hr hm hf
  have hC : Continuous (fun t => configCompatibility K (perturbDensity μ f t)) := by
    simp_rw [he]
    fun_prop
  have hq (x : X) : Continuous (fun t => perturbDensity μ f t x) := by
    unfold perturbDensity
    fun_prop
  have hCp : ∀ᶠ t in nhds (0 : ℝ), 0 < configCompatibility K (perturbDensity μ f t) :=
    hC.continuousAt.eventually (lt_mem_nhds (by simpa [he] using hp))
  have hqp : ∀ᶠ t in nhds (0 : ℝ), ∀ x, 0 < perturbDensity μ f t x :=
    eventually_all.mpr fun x => (hq x).continuousAt.eventually
      (lt_mem_nhds (by simpa [perturbDensity] using hμ x))
  filter_upwards [hCp, hqp] with t ht ht'
  unfold configFreeEnergy finiteKL
  apply DifferentiableAt.sub
  · apply DifferentiableAt.const_mul
    have hD : DifferentiableAt ℝ (fun y => configCompatibility K (perturbDensity μ f y)) t := by
      simp_rw [he]
      fun_prop
    exact hD.log ht.ne'
  · apply DifferentiableAt.sum
    intro x _
    have hx : DifferentiableAt ℝ (fun t => perturbDensity μ f t x) t := by
      unfold perturbDensity
      fun_prop
    exact hx.mul ((hx.log (ht' x).ne').sub (differentiableAt_const _))

/-- Strict one-dimensional local stability and instability for admissible
density perturbations. -/
theorem spectral_threshold_directional_local_extrema {X : Type*} [Fintype X]
    (γ p : ℝ) (K : X → X → ℝ) (μ f : X → ℝ)
    (hp : 0 < p) (hμ : ∀ x, 0 < μ x) (hs : ∀ x y, K x y = K y x)
    (hr : ∀ x, ∑ y, K x y * μ y = p)
    (hm : ∑ x, μ x = 1) (hf : ∑ x, μ x * f x = 0) :
    let F (t : ℝ) := configFreeEnergy γ K μ (perturbDensity μ f t)
    let hessian := (2*γ/p) * weightedQuadratic K μ f - weightedNormSq μ f
    (hessian < 0 → ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), F t < F 0) ∧
    (0 < hessian → ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), F 0 < F t) := by
  let F (t : ℝ) := configFreeEnergy γ K μ (perturbDensity μ f t)
  have hd := uniform_is_stationary γ p K μ f hp hμ hs hr hm hf
  have hdd := general_variational_second_variation γ p K μ f hp hμ hs hr hm hf
  have hdiff := configPerturbation_locally_differentiable γ p K μ f hp hμ hs hr hm hf
  refine ⟨fun h => strict_local_max_of_negative_second hd.deriv hdd h hdiff, fun h => ?_⟩
  have hn : deriv (fun t => -F t) =ᶠ[nhds 0] fun t => -deriv F t := by
    filter_upwards [hdiff] with t ht
    exact ((ht.hasDerivAt).neg).deriv
  have he := strict_local_max_of_negative_second (by simpa using hd.neg.deriv)
    (hdd.neg.congr_of_eventuallyEq hn) (neg_neg_of_pos h) (hdiff.mono fun _ ht => ht.neg)
  exact he.mono fun _ ht => neg_lt_neg_iff.mp ht

private theorem relative_entropy_scalar_lower {d x : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hx : |x| ≤ d) :
    x^2/(2*(1+d)) ≤ (1+x)*Real.log (1+x) - x := by
  have hp (y : ℝ) (hy : y ∈ Icc (-d) d) : 0 < 1+y := by linarith [hy.1]
  let g (y : ℝ) := Real.log (1+y) - y/(1+d)
  let F (y : ℝ) := (1+y)*Real.log (1+y) - y - y^2/(2*(1+d))
  have hg (y : ℝ) (hy : y ∈ Icc (-d) d) :
      HasDerivAt g (1/(1+y)-1/(1+d)) y := by
    simpa [g] using (((hasDerivAt_id y).const_add 1).log (hp y hy).ne').sub
      ((hasDerivAt_id y).div_const (1+d))
  have hgmono : MonotoneOn g (Icc (-d) d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hg y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' := interior_subset hy
    rw [(hg y hy').deriv]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (hp y hy') (add_le_add_left hy'.2 1))
  have hF (y : ℝ) (hy : y ∈ Icc (-d) d) : HasDerivAt F (g y) y := by
    have hl := ((hasDerivAt_id y).const_add 1).log (hp y hy).ne'
    convert ((((hasDerivAt_id y).const_add 1).mul hl).sub (hasDerivAt_id y)).sub
      (((hasDerivAt_id y).pow 2).div_const (2*(1+d))) using 1
    simp only [g, id, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [(hp y hy).ne', (show (1+d : ℝ) ≠ 0 by positivity)]
    ring
  have hz : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hmin : F 0 ≤ F x := by
    have hxm : x ∈ Icc (-d) d := abs_le.mp hx
    rcases le_total 0 x with h | h
    · have hm : MonotoneOn F (Icc 0 d) := by
        have hi : Icc (0:ℝ) d ⊆ Icc (-d) d := fun y hy => ⟨by linarith [hy.1], hy.2⟩
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun y hy => (hF y (hi hy)).continuousAt.continuousWithinAt)
          (fun y hy => (hF y (hi (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        have hy' := interior_subset hy
        rw [(hF y (hi hy')).deriv, ← hg0]
        exact hgmono hz (hi hy') hy'.1
      exact hm ⟨le_rfl, hd.le⟩ ⟨h, hxm.2⟩ h
    · have hm : AntitoneOn F (Icc (-d) 0) := by
        have hi : Icc (-d) (0:ℝ) ⊆ Icc (-d) d := fun y hy => ⟨hy.1, hy.2.trans hd.le⟩
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun y hy => (hF y (hi hy)).continuousAt.continuousWithinAt)
          (fun y hy => (hF y (hi (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        have hy' := interior_subset hy
        rw [(hF y (hi hy')).deriv, ← hg0]
        exact hgmono (hi hy') hz hy'.2
      exact hm ⟨hxm.1, h⟩ ⟨by linarith, le_rfl⟩ h
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hmin
  exact sub_nonneg.mp hmin

/-- A single neighborhood works for every direction in the probability
simplex below the spectral threshold. -/
theorem spectral_threshold_strict_local_stability {X : Type*} [Fintype X]
    (γ p lam : ℝ) (K : X → X → ℝ) (μ : X → ℝ)
    (hγ : 0 ≤ γ) (hp : 0 < p) (hl : 0 < lam) (hμ : ∀ x, 0 < μ x)
    (hs : ∀ x y, K x y = K y x) (hr : ∀ x, ∑ y, K x y * μ y = p)
    (hm : ∑ x, μ x = 1)
    (hRay : ∀ f : X → ℝ, (∑ x, μ x * f x = 0) →
      weightedQuadratic K μ f ≤ lam * weightedNormSq μ f)
    (hsub : γ < p/(2*lam)) :
    ∃ δ > 0, ∀ f : X → ℝ, (∑ x, μ x * f x = 0) → f ≠ 0 →
      (∀ x, |f x| ≤ δ) →
      0 < configCompatibility K (perturbDensity μ f 1) ∧
      configFreeEnergy γ K μ (perturbDensity μ f 1) < configFreeEnergy γ K μ μ := by
  let C (f : X → ℝ) := configCompatibility K (perturbDensity μ f 1)
  let k := γ*lam/p
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk' : k < 1/2 := by
    dsimp [k]
    apply (div_lt_iff₀ hp).mpr
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2*lam)).mp hsub]
  have h0 : Continuous C := by unfold C configCompatibility perturbDensity; fun_prop
  have hC0 : C 0 = p := by
    rw [show C 0 = configCompatibility K (perturbDensity μ 0 1) by rfl,
      compatibility_perturbation K μ 0 p 1 hs hr hm (by simp)]
    simp [weightedQuadratic]
  have hc : ∀ᶠ f in nhds (0 : X → ℝ), 0 < C f :=
    h0.continuousAt.eventually (lt_mem_nhds (by simpa [hC0] using hp))
  obtain ⟨r, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hc
  have hcoef : ContinuousAt (fun δ : ℝ => 1/(2*(1+δ))) 0 := by
    apply continuousAt_const.div
    · fun_prop
    · norm_num
  have hc' : ∀ᶠ δ in nhds (0 : ℝ), k < 1/(2*(1+δ)) :=
    hcoef.eventually (lt_mem_nhds (by simpa using hk'))
  obtain ⟨δ₀, hδ₀, hδb⟩ := Metric.eventually_nhds_iff_ball.mp hc'
  let δ := min r (min δ₀ 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ < r := by
    dsimp [δ]
    linarith [min_le_left r (min δ₀ 1)]
  have hδ₁ : δ < 1 := by
    dsimp [δ]
    linarith [(min_le_right r (min δ₀ 1)).trans (min_le_right δ₀ 1)]
  have hδδ : δ < δ₀ := by
    dsimp [δ]
    linarith [(min_le_right r (min δ₀ 1)).trans (min_le_left δ₀ 1)]
  have hstrict := hδb δ (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ] using hδδ)
  refine ⟨δ, hδ, fun f hf hne hb => ?_⟩
  have hmem : f ∈ Metric.ball (0 : X → ℝ) r := by
    apply (Metric.mem_ball).mpr
    rw [dist_pi_lt_iff hr₀]
    exact fun x => by simpa [Real.dist_eq] using (hb x).trans_lt hδr
  have hC := hball f hmem
  refine ⟨hC, ?_⟩
  have hbase : configCompatibility K μ = p := by
    have hh : C 0 = configCompatibility K μ := by
      have he : perturbDensity μ 0 1 = μ := by funext x; simp [perturbDensity]
      exact congrArg (configCompatibility K) he
    exact hh.symm.trans hC0
  have heq : C f = p + weightedQuadratic K μ f := by
    simpa [C] using compatibility_perturbation K μ f p 1 hs hr hm hf
  have hlog := Real.log_le_sub_one_of_pos (div_pos hC hp)
  rw [Real.log_div hC.ne' hp.ne', heq] at hlog
  have hlog' : Real.log (C f) - Real.log p ≤ weightedQuadratic K μ f/p := by
    rw [heq]
    linarith [show (p+weightedQuadratic K μ f)/p - 1 = weightedQuadratic K μ f/p by
      field_simp]
  have hKL : weightedNormSq μ f / (2*(1+δ)) ≤ finiteKL (perturbDensity μ f 1) μ := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
      mul_le_mul_of_nonneg_left (relative_entropy_scalar_lower hδ hδ₁ (hb x)) (hμ x).le)
    have hident (x : X) : μ x * (f x^2/(2*(1+δ))) =
      μ x * f x^2 / (2*(1+δ)) := by ring
    simp_rw [hident, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, hf, sub_zero] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro x _
    have hpos : 0 < 1+f x := by linarith [(abs_le.mp (hb x)).1]
    simp only [perturbDensity, one_mul, Real.log_mul (hμ x).ne' hpos.ne']
    ring
  have hn : 0 < weightedNormSq μ f := by
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      classical
      exact not_forall.mp (fun h => hne (funext h))
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hμ y).le (sq_nonneg _))
      ⟨x, Finset.mem_univ x, mul_pos (hμ x) (sq_pos_of_ne_zero hx)⟩
  have hQ := mul_le_mul_of_nonneg_left (hRay f hf) (show 0 ≤ γ/p by positivity)
  have hh := mul_lt_mul_of_pos_right hstrict hn
  have hterm := mul_le_mul_of_nonneg_left hlog' hγ
  rw [show γ * (weightedQuadratic K μ f / p) = γ/p * weightedQuadratic K μ f by ring] at hterm
  unfold configFreeEnergy
  rw [hbase, show finiteKL μ μ = 0 by simp [finiteKL], sub_zero]
  change γ * Real.log (C f) - _ < _
  dsimp only [k] at hh
  rw [one_div_mul_eq_div] at hh
  linarith only [hterm, hQ, hh, hKL,
    show γ / p * (lam * weightedNormSq μ f) = γ * lam / p * weightedNormSq μ f by ring]

private theorem circle_integral_modes (k : ℕ) (hk : k ≠ 0) :
    (∫ b in (0 : ℝ)..2*Real.pi, Real.cos ((k : ℝ)*b)) = 0 ∧
    (∫ b in (0 : ℝ)..2*Real.pi, Real.sin ((k : ℝ)*b)) = 0 := by
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun b : ℝ => Real.sin ((k : ℝ)*b) / k)
    (f' := fun b : ℝ => Real.cos ((k : ℝ)*b))
    (a := 0) (b := 2*Real.pi) (fun b _ => by
      convert (((Real.hasDerivAt_sin ((k : ℝ)*b)).comp b
        ((hasDerivAt_id b).const_mul (k : ℝ))).div_const (k : ℝ)) using 1
      field_simp)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun b : ℝ => -Real.cos ((k : ℝ)*b) / k)
    (f' := fun b : ℝ => Real.sin ((k : ℝ)*b))
    (a := 0) (b := 2*Real.pi) (fun b _ => by
      convert ((((Real.hasDerivAt_cos ((k : ℝ)*b)).comp b
        ((hasDerivAt_id b).const_mul (k : ℝ))).neg).div_const (k : ℝ)) using 1
      field_simp [hkr])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have he : Real.sin ((k : ℝ)*(2*Real.pi)) = 0 := by
    rw [← mul_assoc, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.sin_nat_mul_pi]
  simpa [he, Real.cos_nat_mul_two_pi] using And.intro h₁ h₂

theorem circle_overlap_spectral_match (a : ℝ) :
    (1/(2*Real.pi)) * (∫ b in (0 : ℝ)..2*Real.pi, overlapK a b) = 1/2 ∧
    (1/(2*Real.pi)) * (∫ b in (0 : ℝ)..2*Real.pi, overlapK a b * Real.cos (2*b)) =
      (1/4) * Real.cos (2*a) := by
  have hcos₂ := (circle_integral_modes 2 (by decide)).1
  have hsin₂ := (circle_integral_modes 2 (by decide)).2
  have hcos₄ := (circle_integral_modes 4 (by decide)).1
  have hsin₄ := (circle_integral_modes 4 (by decide)).2
  push_cast at hcos₂ hsin₂ hcos₄ hsin₄
  have hk (b : ℝ) : overlapK a b = (1/2) +
      ((1/2) * Real.cos (2*a)) * Real.cos (2*b) +
      ((1/2) * Real.sin (2*a)) * Real.sin (2*b) := by
    linarith [overlapK_twice a b]
  have hh (b : ℝ) : overlapK a b * Real.cos (2*b) =
      (1/2) * Real.cos (2*b) + ((1/4)*Real.cos (2*a)) +
      ((1/4)*Real.cos (2*a)) * Real.cos (4*b) +
      ((1/4)*Real.sin (2*a)) * Real.sin (4*b) := by
    have hc := Real.cos_two_mul (2*b)
    have hs := Real.sin_two_mul (2*b)
    rw [show 2*(2*b) = 4*b by ring] at hc hs
    rw [hk, hc, hs]
    ring
  constructor
  · simp_rw [hk]
    repeat rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos₂, hsin₂]
    simp
    field_simp [Real.pi_ne_zero]
  · simp_rw [hh]
    repeat rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, hcos₂, hcos₄, hsin₄, mul_zero,
      zero_add, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]

private def pottsKernel (x y : Fin 4) : ℝ := if x = y then 1 else 0
private def pottsUniform (_ : Fin 4) : ℝ := 1/4
private def pottsPeaked (x : Fin 4) : ℝ := if x = 0 then 2/5 else 1/5

theorem potts_first_order_before_spinodal :
    (∀ x, compatibilityOperator pottsKernel pottsUniform (fun _ => 1) x = 1/4) ∧
    (∀ (f : Fin 4 → ℝ) x, compatibilityOperator pottsKernel pottsUniform f x = (1/4)*f x) ∧
    ∃ γ : ℝ, 0 < γ ∧ γ < 1/2 ∧
      (∀ x, 0 < pottsPeaked x) ∧ (∑ x, pottsPeaked x) = 1 ∧
      configFreeEnergy γ pottsKernel pottsUniform pottsUniform <
        configFreeEnergy γ pottsKernel pottsUniform pottsPeaked := by
  have hT (f : Fin 4 → ℝ) (x : Fin 4) :
      compatibilityOperator pottsKernel pottsUniform f x = (1/4)*f x := by
    simp [compatibilityOperator, pottsKernel, pottsUniform, Finset.sum_ite_eq]
  refine ⟨fun x => by rw [hT, mul_one], hT, ?_⟩
  have hu : configCompatibility pottsKernel pottsUniform = 1/4 := by
    norm_num [configCompatibility, pottsKernel, pottsUniform, Fin.sum_univ_four]
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  have hp : configCompatibility pottsKernel pottsPeaked = 7/25 := by
    simp only [configCompatibility, pottsKernel, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    norm_num [pottsPeaked, Fin.sum_univ_four, h2, h3]
  have hKL : finiteKL pottsPeaked pottsUniform =
      (2/5) * Real.log (8/5) + (3/5) * Real.log (4/5) := by
    norm_num [finiteKL, pottsPeaked, pottsUniform, Fin.sum_univ_four, h2, h3, ← Real.log_div]
    ring
  let D := finiteKL pottsPeaked pottsUniform
  let R := Real.log (28/25)
  have hR : 0 < R := Real.log_pos (by norm_num : 1 < (28/25 : ℝ))
  have hstrict : D < (1/2)*R := by
    have h := Real.strictMonoOn_log
      (show (8/5 : ℝ)^4 * (4/5)^6 ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi])
      (show (28/25 : ℝ)^5 ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi])
      (show (8/5 : ℝ)^4 * (4/5)^6 < (28/25)^5 by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    dsimp [D, R]
    rw [hKL]
    norm_num at h
    linarith
  have hbound : max 0 (D/R) < 1/2 := max_lt (by norm_num) ((div_lt_iff₀ hR).mpr hstrict)
  obtain ⟨γ, hγ, hγ'⟩ := exists_between hbound
  refine ⟨γ, (le_max_left _ _).trans_lt hγ, hγ', ?_, ?_, ?_⟩
  · intro x
    unfold pottsPeaked
    split_ifs <;> norm_num
  · norm_num [pottsPeaked, Fin.sum_univ_four, h2, h3]
  · have hd : D < γ*R := (div_lt_iff₀ hR).mp ((le_max_right _ _).trans_lt hγ)
    have hl : R = Real.log (7/25) - Real.log (1/4) := by
      change Real.log (28/25) = _
      rw [← Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    rw [hl] at hd
    unfold configFreeEnergy
    rw [hu, hp, show finiteKL pottsUniform pottsUniform = 0 by simp [finiteKL]]
    dsimp [D] at hd
    linarith

end

end TongWorld
