import TongWorld.HaarLaplace
import TongWorld.SparseEdgeSum

/-!
# Integrated harmonic weights at and below the tree threshold

The exponential moment estimate costs at most a linear factor at the
threshold. Restricting to amplitudes above δ recovers the explicit
positive rate δ² − γ log(1 + bδ²).
-/

namespace TongWorld
open MeasureTheory Filter

variable {n j M : ℕ} {γ b : ℝ}

private theorem power_critical_integrable (n j : ℕ) :
    Integrable (fun θ => Real.exp ((n:ℝ) * harmonicPower j θ)) (circleProduct n) := by
  simpa only [one_mul, harmonicPower] using haar_mgf_integrable n j (zero_le_one : (0:ℝ) ≤ 1)

theorem harmonicWeight_upper (hn : 0 < n) (hj : 0 < j) (hγ : 0 ≤ γ) (hb : 0 ≤ b)
    (hM : (M:ℝ) ≤ γ*n) (ht : γ*b ≤ 1) :
    (∫ θ, harmonicWeight j M b θ ∂circleProduct n) ≤ Real.exp 1 * n := by
  have hi := haar_mgf_integrable n j (mul_nonneg hγ hb)
  refine (integral_mono (harmonicWeight_integrable n j M hb) hi
    (weight_exponential hM hb j)).trans ?_
  refine (integral_mono hi (power_critical_integrable n j) ?_).trans (haar_mgf_critical hn hj)
  intro θ
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg n) ht)
    (harmonicPower_mem j θ).1

theorem harmonicWeight_susceptibility (hn : 0 < n) (hj : 0 < j)
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hM : (M:ℝ) ≤ γ*n) (ht : γ*b < 1) :
    (∫ θ, ((n:ℝ) * harmonicPower j θ) * harmonicWeight j M b θ ∂circleProduct n)
      ≤ 4 / (1-γ*b)^2 := by
  let a := (1+γ*b)/2
  let t := a-γ*b
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a < 1 := by unfold a; linarith
  have ht' : 0 < t := by unfold t a; linarith
  have h := div_le_div_of_nonneg_right (haar_mgf_bound hn hj ha ha') ht'.le
  refine le_trans ?_ (h.trans_eq ?_)
  · rw [← integral_div]
    refine integral_mono_of_nonneg ?_ ((haar_mgf_integrable n j ha).div_const t) ?_
    · filter_upwards with θ
      have hx := (harmonicPower_mem j θ).1
      change 0 ≤ ((n:ℝ) * harmonicPower j θ) * harmonicWeight j M b θ
      unfold harmonicWeight
      positivity
    filter_upwards with θ
    let x := harmonicPower j θ
    have hx : 0 ≤ x := (harmonicPower_mem j θ).1
    change n * x * harmonicWeight j M b θ ≤ Real.exp (a*n*x) / t
    rw [le_div_iff₀ ht', mul_right_comm]
    have he : n * x * t ≤ Real.exp (n * x * t) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hw : 0 ≤ harmonicWeight j M b θ :=
      pow_nonneg (add_nonneg zero_le_one (mul_nonneg hb hx)) _
    refine (mul_le_mul he (weight_exponential hM hb j θ) hw (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    change Real.exp (n * x * t + γ*b*n*x) = _
    unfold t
    ring_nf
  · have hp : 0 < 1-γ*b := sub_pos.mpr ht
    have ht1 : t = (1-γ*b)/2 := by unfold t a; ring
    have ha1 : 1-a = (1-γ*b)/2 := by unfold a; ring
    rw [ht1,ha1]
    field_simp
    ring

private theorem harmonic_gap (hγ : 0 ≤ γ) (hb : 0 ≤ b) (ht : γ*b ≤ 1)
    {y : ℝ} (hy : 0 < y) :
    0 < y - γ * Real.log (1+b*y) ∧
    ∀ x : ℝ, y ≤ x → γ * Real.log (1+b*x) ≤ x - (y - γ * Real.log (1+b*y)) := by
  have hy' : 0 < 1+b*y := by positivity
  constructor
  · rcases hγ.eq_or_lt with hγ | hγ
    · rw [← hγ, zero_mul, sub_zero]; exact hy
    rcases hb.eq_or_lt with hb | hb
    · rw [← hb, zero_mul, add_zero, Real.log_one, mul_zero, sub_zero]; exact hy
    have hlog := Real.log_lt_sub_one_of_pos hy'
      (ne_of_gt (lt_add_of_pos_right _ (mul_pos hb hy)))
    have hmul := mul_lt_mul_of_pos_left hlog hγ
    have hlim := mul_le_mul_of_nonneg_right ht hy.le
    linarith only [hmul,hlim]
  · intro x hxy
    have hx := hy.trans_le hxy
    have hx' : 0 < 1+b*x := by positivity
    have hlog : Real.log (1+b*x) - Real.log (1+b*y) ≤ b*(x-y) := by
      rw [← Real.log_div hx'.ne' hy'.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hy']
      linarith only [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hxy)) (mul_nonneg hb hy.le)]
    linarith only [mul_le_mul_of_nonneg_left hlog hγ,
      mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hxy)]

theorem harmonicWeight_tail {γ b δ : ℝ} (hγ : 0 ≤ γ) (hb : 0 ≤ b)
    (ht : γ*b ≤ 1) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n j M : ℕ}, 0 < n → 0 < j → (M:ℝ) ≤ γ*n →
      (∫ θ in {θ : Fin n → ℝ | δ ≤ Real.sqrt (harmonicPower j θ)},
        harmonicWeight j M b θ ∂circleProduct n) ≤
        (Real.exp 1 * n) * Real.exp (-c*n) := by
  let c := δ^2 - γ * Real.log (1+b*δ^2)
  obtain ⟨hc,hgap⟩ := harmonic_gap hγ hb ht (sq_pos_of_pos hδ)
  refine ⟨c,hc,?_⟩
  intro n j M hn hj hM
  let A := {θ : Fin n → ℝ | δ ≤ Real.sqrt (harmonicPower j θ)}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (harmonicPower_continuous j).sqrt.measurable
  have hi := (power_critical_integrable n j).mul_const (Real.exp (-c*n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (haar_mgf_critical hn hj) (Real.exp_pos _).le)
  rw [← integral_mul_const]
  refine (setIntegral_mono_on (harmonicWeight_integrable n j M hb).integrableOn
    hi.integrableOn hA ?_).trans (setIntegral_le_integral hi
      (Eventually.of_forall fun θ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  intro θ hθ
  let x := harmonicPower j θ
  have hx : 0 ≤ x := (harmonicPower_mem j θ).1
  have hδx : δ^2 ≤ x := by
    have h := pow_le_pow_left₀ hδ.le (show δ ≤ Real.sqrt x from hθ) 2
    rwa [Real.sq_sqrt hx] at h
  have hg : γ * Real.log (1+b*x) ≤ x-c := hgap x hδx
  have hlog : 0 ≤ Real.log (1+b*x) := Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hb hx))
  change (1+b*x)^M ≤ Real.exp (n*x) * Real.exp (-c*n)
  rw [← Real.exp_add, ← Real.exp_log (show 0 < 1+b*x by positivity), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hM hlog,
    mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg n)]

end TongWorld
