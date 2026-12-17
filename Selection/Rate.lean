import Selection.Types

/-! A polynomial-loss converse uses one count with substantial positive
excess over the target second moment. This avoids any smoothness at unanimity. -/
open Finset Filter Real
open scoped Topology
noncomputable section
namespace Selection

def bias (k : ℕ) (a : ℕ → ℝ) := moment k a / (mass k a * (k:ℝ)^2)
def loss (k : ℕ) (p : ℝ) := -log p / k
def price (q : ℝ) := cost ((1 - √q)/2)

lemma bias_le {k : ℕ} {a : ℕ → ℝ} (ha : Allowed k a)
    (hk : 0 < k) (hp : 0 < mass k a) : bias k a ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < mass k a * (k:ℝ)^2)).mpr
  linarith [cap ha]

lemma witness {k : ℕ} {a : ℕ → ℝ} (ha : Allowed k a)
    (hk : 0 < k) (hp : 0 < mass k a) {q : ℝ} (hq : 0 ≤ q)
    (he : bias k a = q + 1/((k:ℝ)+1)) :
    ∃ j ≤ k, q * (k:ℝ)^2 ≤ score k j ∧ mass k a / ((k:ℝ)+1)^2 ≤ weight k j := by
  let b := mass k a / ((k:ℝ)+1)^2
  have hb : 0 < b := by unfold b; positivity
  have hd := (div_eq_iff (by positivity : 0 < mass k a * (k:ℝ)^2).ne').mp he
  have hid : moment k a - q*(k:ℝ)^2 * mass k a = ((k:ℝ)+1) * ((k:ℝ)^2 * b) := by
    rw [hd]
    unfold b
    field_simp
    ring
  by_contra! h
  have hlt : moment k a - q*(k:ℝ)^2 * mass k a <
      ∑ _j ∈ range (k+1), (k:ℝ)^2 * b := by
    unfold moment mass
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_lt_sum_of_nonempty (by simp)
    intro j hj
    rw [← sub_mul]
    by_cases hqj : q * (k:ℝ)^2 ≤ score k j
    · have hs := (ha j hj).2.trans_lt (h j (Nat.le_of_lt_succ (mem_range.mp hj)) hqj)
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (ha j hj).1)
        (mul_lt_mul_of_pos_left hs (by positivity : 0 < (k:ℝ)^2))
      exact (sub_le_self _ (by positivity)).trans (score_le hj)
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hqj))
        (ha j hj).1) (by positivity)
  rw [hid] at hlt
  simp at hlt

lemma cost_le {x q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (h : q ≤ (1-2*x)^2) :
    price q ≤ cost x := by
  have hs := sqrt_le_sqrt h
  rw [sqrt_sq_eq_abs] at hs
  have hn := sqrt_nonneg q
  unfold price cost
  apply sub_le_sub_left
  rcases le_total 0 (1-2*x) with h'|h'
  · rw [abs_of_nonneg h'] at hs
    apply binEntropy_strictMonoOn.monotoneOn <;> (try constructor) <;> norm_num <;> linarith
  · rw [abs_of_nonpos h'] at hs
    rw [← binEntropy_one_sub x]
    apply binEntropy_strictMonoOn.monotoneOn <;> (try constructor) <;> norm_num <;> linarith

theorem finite_converse {k : ℕ} {a : ℕ → ℝ} (ha : Allowed k a)
    (hk : 0 < k) (hp : 0 < mass k a) {q : ℝ} (hq : 0 ≤ q)
    (he : bias k a = q + 1/((k:ℝ)+1)) :
    price q - 2 * (log ((k:ℝ)+1)/k) ≤ loss k (mass k a) := by
  obtain ⟨j,hj,hs,hw⟩ := witness ha hk hp hq he
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm : price q ≤ cost ((j:ℝ)/k) := by
    apply cost_le (by positivity) ((div_le_one hk').mpr (by exact_mod_cast hj))
    unfold score at hs
    field_simp
    exact (le_div_iff₀ (by positivity)).mpr hs
  have hl := log_le_log (by positivity) hw
  rw [log_div hp.ne' (by positivity), log_pow] at hl
  push_cast at hl
  have ht := (type_bounds hk hj).1
  unfold loss
  field_simp
  apply (div_le_div_iff_of_pos_right hk').mpr
  nlinarith

/-- Agreement after the transcript reduction. -/
def pair (n k : ℕ) (a : ℕ → ℝ) :=
  (moment k a / mass k a - k) / ((n:ℝ)*(n-1))

lemma relation {n k : ℕ} {a : ℕ → ℝ} (hn : 1 < n) (hk : 0 < k)
    (hp : 0 < mass k a) :
    bias k a = (pair n k a * (1-1/(n:ℝ)) + ((k:ℝ)/n)*(1/n)) / ((k:ℝ)/n)^2 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have h : (n:ℝ)-1 ≠ 0 := by linarith
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  unfold bias pair
  field_simp
  ring

lemma invN : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := by
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop

/-- An eventual bound for every strict minorant is the liminf assertion,
including when the losses diverge to positive infinity. -/
theorem sharp_converse {k : ℕ → ℕ} {a : ℕ → ℕ → ℝ} {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c)
    (hs : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 α))
    (hC : Tendsto (fun n => pair n (k n) (a n)) atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, 0 < k n ∧ Allowed (k n) (a n) ∧ 0 < mass (k n) (a n)) :
    c ≤ α^2 ∧ ∀ b < α * price (c/α^2),
      ∀ᶠ n in atTop, b ≤ loss n (mass (k n) (a n)) := by
  have ht : Tendsto k atTop atTop := by
    have hh := hs.pos_mul_atTop hα (tendsto_natCast_atTop_atTop (R := ℝ))
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hm : Tendsto (fun n => bias (k n) (a n)) atTop (𝓝 (c/α^2)) := by
    have hh := ((hC.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub invN)).add
      (hs.mul invN)).div (hs.pow 2) (by positivity)
    simp only [sub_zero, mul_one, mul_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [h,eventually_gt_atTop 1] with n hn hn'
    exact (relation hn' hn.1 hn.2.2).symm
  constructor
  · apply (div_le_one (by positivity : 0 < α^2)).mp
    apply le_of_tendsto hm
    filter_upwards [h] with n hn
    exact bias_le hn.2.1 hn.1 hn.2.2
  intro b hb
  have hq := hm.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht)
  simp only [sub_zero, Function.comp_def] at hq
  have hr := (tendsto_const_nhds (x := log 2)).sub
    (binEntropy_continuous.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x := (1:ℝ))).sub hq.sqrt).div_const 2))
  have hh := hs.mul (hr.sub ((overhead.comp ht).const_mul 2))
  simp only [mul_zero, sub_zero, Function.comp_def] at hh
  filter_upwards [h,hh.eventually_const_lt hb,hq.eventually_const_lt
    (by positivity : 0 < c/α^2)] with n hn h1 h2
  refine h1.le.trans ?_
  have hf := finite_converse hn.2.1 hn.1 hn.2.2 h2.le (by ring)
  have he : loss n (mass (k n) (a n)) = ((k n:ℝ)/n) * loss (k n) (mass (k n) (a n)) := by
    unfold loss
    have hk := hn.1
    rw [div_mul_div_comm, mul_comm _ (-log _), mul_div_mul_right _ _ (by positivity)]
  rw [he]
  exact mul_le_mul_of_nonneg_left hf (by positivity)
