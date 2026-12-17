import Selection.Finite

/-! Exact type bounds, including the two unanimous words. -/
open Finset Filter Real
open scoped Topology
noncomputable section
namespace Selection

def tilt (k : ℕ) (x : ℝ) (i : ℕ) :=
  x^i * (1-x)^(k-i) * (k.choose i : ℝ)

lemma adjacent (k i : ℕ) (x : ℝ) (hi : i < k) :
    tilt k x (i+1) * ((i:ℝ)+1) * (1-x) = tilt k x i * (k-(i:ℝ)) * x := by
  have he := congrArg Nat.cast (Nat.choose_succ_right_eq k i) (α := ℕ) (β := ℝ)
  push_cast [Nat.cast_sub hi.le] at he
  unfold tilt
  rw [pow_succ, show k-i = k-(i+1)+1 by omega, pow_succ]
  linear_combination x^i * (1-x)^(k-(i+1)) * x * (1-x) * he

lemma mode {k j : ℕ} {x : ℝ} (hj : j ≤ k) (hx : 0 ≤ x) (hy : x < 1)
    (he : (k:ℝ)*x = j) (i : ℕ) (hi : i ≤ k) : tilt k x i ≤ tilt k x j := by
  have step (l : ℕ) (hl : l < k) :
      (tilt k x (l+1) - tilt k x l) * (((l:ℝ)+1)*(1-x)) =
        tilt k x l * (j - (l:ℝ) - (1-x)) := by
    rw [← he]
    linear_combination adjacent k l x hl
  have hn (l : ℕ) : 0 ≤ tilt k x l := by
    have : 0 ≤ 1-x := by linarith
    unfold tilt
    positivity
  rcases le_total i j with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ l hl ih =>
      have h' : (l:ℝ)+1 ≤ j := by exact_mod_cast hl
      have hpos := mul_nonneg (hn l) (show 0 ≤ (j:ℝ)-l-(1-x) by linarith)
      rw [← step l (by omega)] at hpos
      exact (sub_nonneg.mp (nonneg_of_mul_nonneg_left hpos
        (mul_pos (by positivity) (by linarith)))).trans (ih (by omega))
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ l hl ih =>
      have h' : (j:ℝ) ≤ l := by exact_mod_cast hl
      have hneg := mul_nonpos_of_nonneg_of_nonpos (hn l) (show (j:ℝ)-l-(1-x) ≤ 0 by linarith)
      rw [← step l (by omega)] at hneg
      exact (sub_nonpos.mp (nonpos_of_mul_nonpos_left hneg
        (mul_pos (by positivity) (by linarith)))).trans (ih (by omega))

def cost (x : ℝ) := log 2 - binEntropy x

lemma weight_pos {k j : ℕ} (h : j ≤ k) : 0 < weight k j :=
  div_pos (by exact_mod_cast Nat.choose_pos h) (by positivity)

theorem type_bounds {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    let d := -log (weight k j) - k * cost ((j:ℝ)/k)
    0 ≤ d ∧ d ≤ log ((k:ℝ)+1) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl : 0 ≤ log ((k:ℝ)+1) := log_nonneg (by linarith)
  have hw : -log (weight k j) = (k:ℝ)*log 2 - log (k.choose j) := by
    unfold weight
    rw [log_div (by exact_mod_cast (Nat.choose_pos hj).ne') (by positivity), log_pow]
    ring
  rw [hw]
  by_cases eq : j = k
  · subst j
    simp [cost, div_self hk'.ne', hl]
  by_cases ez : j = 0
  · subst j
    simp [cost, hl]
  let x := (j:ℝ)/k
  have hx : 0 < x := by unfold x; positivity
  have hy : x < 1 := (div_lt_one hk').mpr (by exact_mod_cast lt_of_le_of_ne hj eq)
  have hq : 0 < 1-x := by linarith
  have he : (k:ℝ)*x = j := mul_div_cancel₀ _ hk'.ne'
  have hs : ∑ i ∈ range (k+1), tilt k x i = 1 := by
    unfold tilt
    rw [← add_pow, show x+(1-x) = 1 by ring, one_pow]
  have hpos : 0 < (k.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  have ht : 0 < tilt k x j := by unfold tilt; positivity
  have hu : tilt k x j ≤ 1 := by
    rw [← hs]
    apply single_le_sum _ (mem_range.mpr (Nat.lt_succ_of_le hj))
    intro i _
    unfold tilt
    positivity
  have hd : 1 ≤ ((k:ℝ)+1) * tilt k x j := by
    nth_rw 1 [← hs]
    calc
      _ ≤ ∑ _i ∈ range (k+1), tilt k x j :=
        sum_le_sum fun i hi => mode hj hx.le hy he i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = _ := by simp
  have ht' : log (tilt k x j) = log (k.choose j) - k*binEntropy x := by
    unfold tilt binEntropy
    rw [log_mul (by positivity) hpos.ne', log_mul (by positivity) (by positivity),
      log_pow, log_pow, Nat.cast_sub hj, log_inv, log_inv]
    linear_combination (log (1-x) - log x) * he
  have hleft := log_nonpos ht.le hu
  have hright := log_nonneg hd
  rw [log_mul (by positivity) ht.ne'] at hright
  change 0 ≤ _ - (k:ℝ)*cost x ∧ _ - (k:ℝ)*cost x ≤ _
  unfold cost
  constructor <;> linarith

lemma overhead : Tendsto (fun n : ℕ => log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h' := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have h'' : Tendsto (fun n : ℕ => (1:ℝ) + 1/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  apply (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa using h'.mul h'').congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
