import Selection.Rate

/-! Achievability, with a fair boundary coin on the two reflected shells. -/
open Finset Filter Real
open scoped Topology
noncomputable section
namespace Selection

def radius (δ : ℝ) (n : ℕ) := ⌊δ * n⌋₊

lemma rad_frac {δ : ℝ} (hd : 0 ≤ δ) :
    Tendsto (fun n : ℕ => (radius δ n:ℝ)/n) atTop (𝓝 δ) :=
  (tendsto_nat_floor_mul_div_atTop hd).comp tendsto_natCast_atTop_atTop

lemma rad_small {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) {n : ℕ} (hn : 0 < n) :
    2 * radius δ n < n := by
  have h : (radius δ n:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
  have h' : (0:ℝ) < n := by exact_mod_cast hn
  exact_mod_cast (show 2 * (radius δ n:ℝ) < n by nlinarith)

lemma sandwich_rate {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) {p : ℕ → ℝ}
    (h : ∀ n : ℕ, 0 < n → weight n (radius δ n) ≤ p n ∧
      p n ≤ ((n:ℝ)+1)^2 * weight n (radius δ n)) :
    Tendsto (fun n => loss n (p n)) atTop (𝓝 (cost δ)) := by
  have hc := (tendsto_const_nhds (x := log 2)).sub
    (binEntropy_continuous.continuousAt.tendsto.comp (rad_frac hd))
  have hl := hc.sub (overhead.const_mul 2)
  have hu := hc.add overhead
  simp only [mul_zero, sub_zero, add_zero, Function.comp_def] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hj := rad_small hd hd' hn
    have hw := weight_pos (show radius δ n ≤ n by omega)
    have hf := log_le_log (hw.trans_le (h n hn).1) (h n hn).2
    rw [log_mul (by positivity) hw.ne', log_pow] at hf
    push_cast at hf
    have ht := (type_bounds hn (show radius δ n ≤ n by omega)).1
    unfold cost at ht
    unfold loss
    field_simp
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mpr
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hj := rad_small hd hd' hn
    have hw := weight_pos (show radius δ n ≤ n by omega)
    have hf := log_le_log hw (h n hn).1
    have ht := (type_bounds hn (show radius δ n ≤ n by omega)).2
    unfold cost at ht
    unfold loss
    field_simp
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mpr
    nlinarith

def shell (k r i : ℕ) : ℝ :=
  ((if i = r then weight k r else 0) + (if i = k-r then weight k r else 0))/2

lemma shell_data {k r : ℕ} (hr : r ≤ k) :
    Allowed k (shell k r) ∧ mass k (shell k r) = weight k r ∧
    moment k (shell k r) = score k r * weight k r := by
  have h1 : r ∈ range (k+1) := mem_range.mpr (by omega)
  have h2 : k-r ∈ range (k+1) := mem_range.mpr (by omega)
  have hs : score k (k-r) = score k r := by unfold score; rw [Nat.cast_sub hr]; ring
  refine ⟨?_,?_,?_⟩
  · intro i _
    have h : weight k (k-r) = weight k r := by unfold weight; rw [Nat.choose_symm hr]
    have ha : (if i = r then weight k r else 0) ≤ weight k i := by
      split <;> first | subst i; exact le_rfl | exact weight_nonneg _ _
    have hb : (if i = k-r then weight k r else 0) ≤ weight k i := by
      split <;> first | subst i; exact h.ge | exact weight_nonneg _ _
    unfold shell
    constructor
    · have hw := weight_nonneg k r
      split_ifs <;> positivity
    · linarith
  · simp only [mass, shell, div_eq_mul_inv, ← sum_mul, sum_add_distrib,
      sum_ite_eq', if_pos h1, if_pos h2]
    ring
  · simp only [moment, shell, div_eq_mul_inv, ← mul_assoc, mul_add, mul_ite,
      mul_zero, ← sum_mul, sum_add_distrib, sum_ite_eq', if_pos h1, if_pos h2, hs]
    ring

theorem sharp_example {k : ℕ → ℕ} {α δ : ℝ} (hα : 0 < α)
    (hs : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 α)) (hd : 0 ≤ δ) (hd' : δ < 1/2) :
    let a := fun n => shell (k n) (radius δ (k n))
    (∀ᶠ n in atTop, Allowed (k n) (a n) ∧ 0 < mass (k n) (a n)) ∧
    Tendsto (fun n => pair n (k n) (a n)) atTop (𝓝 (α^2*(1-2*δ)^2)) ∧
    Tendsto (fun n => loss n (mass (k n) (a n))) atTop (𝓝 (α * cost δ)) := by
  have ht : Tendsto k atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hs.pos_mul_atTop hα (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hh := ht.eventually (eventually_gt_atTop 0)
  have hj (n : ℕ) (hn : 0 < k n) : radius δ (k n) ≤ k n := by
    have := rad_small hd hd' hn
    omega
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hh] with n hn
    obtain ⟨h1,h2,_⟩ := shell_data (hj n hn)
    exact ⟨h1,h2.symm ▸ weight_pos (hj n hn)⟩
  · have hu := (tendsto_const_nhds (x := (1:ℝ))).sub (((rad_frac hd).comp ht).const_mul 2)
    have hl := (((hs.pow 2).mul (hu.pow 2)).sub (hs.mul invN)).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub invN) (by norm_num)
    simp only [mul_zero, sub_zero, div_one, Function.comp_def] at hl
    apply hl.congr'
    filter_upwards [hh, eventually_gt_atTop 1] with n hn hn'
    obtain ⟨_,hm,hv⟩ := shell_data (hj n hn)
    have hw := weight_pos (hj n hn)
    have h1 : (1:ℝ) < n := by exact_mod_cast hn'
    have h2 : (n:ℝ)-1 ≠ 0 := by linarith
    unfold pair
    rw [hm,hv,mul_div_cancel_right₀ _ hw.ne']
    unfold score
    field_simp
    ring
  · have hw : Tendsto (fun n => loss n (weight n (radius δ n))) atTop (𝓝 (cost δ)) := by
      apply sandwich_rate hd hd'
      intro n hn
      exact ⟨le_rfl, le_mul_of_one_le_left (weight_nonneg _ _) (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)])⟩
    apply (hs.mul (hw.comp ht)).congr'
    filter_upwards [hh] with n hn
    rw [(shell_data (hj n hn)).2.1]
    simp only [Function.comp_def, loss]
    rw [div_mul_div_comm, mul_comm _ (-log _), mul_div_mul_right _ _ (by positivity)]
