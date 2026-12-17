import Selection.Sharp

/-! H n t counts binary words with strictly fewer than t errors.
Keeping t exclusive makes a flip at zero remaining budget impossible. -/
open Finset Filter Real
open scoped Topology
noncomputable section
namespace Selection

def H (n t : ℕ) : ℝ := ∑ j ∈ range t, (n.choose j : ℝ)

@[simp] lemma H_zero (n : ℕ) : H n 0 = 0 := by simp [H]
lemma H_step (n r : ℕ) : H n (r+1) = H n r + n.choose r := sum_range_succ _ _
lemma H_pos (n r : ℕ) : 0 < H n (r+1) := by
  induction r with
  | zero => simp [H_step]
  | succ r ih => rw [H_step]; positivity

lemma split_ball (n r : ℕ) : H (n+1) (r+1) = H n (r+1) + H n r := by
  induction r with
  | zero => simp [H_step]
  | succ r ih =>
    rw [H_step (n+1), ih, H_step n (r+1), Nat.choose, Nat.cast_add, H_step n r]
    ring

def ballProb (n r : ℕ) := 2 * H n (r+1) / 2^n

/-- The two orientations cannot both fit. -/
lemma disjoint_balls {n r j : ℕ} (hr : 2*r < n) (hj : j ≤ r) : ¬ n-j ≤ r := by omega

theorem ball_rate {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) :
    Tendsto (fun n => loss n (ballProb n (radius δ n))) atTop (𝓝 (cost δ)) := by
  apply sandwich_rate hd hd'
  intro n hn
  let r := radius δ n
  have hr : 2*r < n := rad_small hd hd' hn
  have hl : (n.choose r:ℝ) ≤ H n (r+1) :=
    single_le_sum (f := fun j => (n.choose j:ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_self r))
  have hu : H n (r+1) ≤ ((r:ℝ)+1) * n.choose r := by
    calc
      _ ≤ ∑ _j ∈ range (r+1), (n.choose r:ℝ) := by
        apply sum_le_sum
        intro j hj
        have h : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
        suffices n.choose j ≤ n.choose r by exact_mod_cast this
        induction h using Nat.decreasingInduction with
        | self => exact le_rfl
        | of_succ l hl ih =>
          exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans
            (ih (mem_range.mpr (by omega)))
      _ = _ := by simp
  have hb : (r:ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  change weight n r ≤ ballProb n r ∧ ballProb n r ≤ ((n:ℝ)+1)^2 * weight n r
  unfold weight ballProb
  rw [← mul_div_assoc]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [H_pos n r]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have h := mul_le_mul_of_nonneg_right (show 2*((r:ℝ)+1) ≤ ((n:ℝ)+1)^2 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) (n.choose r))
    linarith

/-- Total shortfall in error count below the outer shell. -/
def deficit (n r : ℕ) := (r:ℝ)*H (n+1) (r+1) - ((n:ℝ)+1)*H n r

lemma deficit_step (n r : ℕ) :
    deficit n (r+1) = deficit n r + H (n+1) (r+1) := by
  have he := congrArg Nat.cast (Nat.succ_mul_choose_eq n r) (α := ℕ) (β := ℝ)
  push_cast at he
  unfold deficit
  rw [H_step (n+1) (r+1), H_step n r, Nat.cast_succ]
  linarith

lemma deficit_bounds (n r : ℕ) (hr : 2*r < n+1) :
    0 ≤ deficit n r ∧ ((n:ℝ)+1-2*r)*deficit n r ≤ 2*r*H (n+1) (r+1) := by
  induction r with
  | zero => simp [deficit]
  | succ r ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    rw [deficit_step]
    have h3 := H_pos (n+1) r
    constructor
    · positivity
    push_cast
    have he : H (n+1) (r+1) ≤ 2 * H n (r+1) := by
      rw [split_ball,H_step n r]
      linarith [Nat.cast_nonneg (α := ℝ) (n.choose r)]
    have hf : 0 ≤ deficit n (r+1) := by rw [deficit_step]; positivity
    unfold deficit at hf
    push_cast at hf
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)+1 by positivity)]

def flipProb (n r : ℕ) := H (n-1) r / H n (r+1)

lemma flip_bounds {n r : ℕ} (hr : 2*r < n) :
    (r:ℝ)/n - 1/((n:ℝ)-2*r) ≤ flipProb n r ∧ flipProb n r ≤ (r:ℝ)/n := by
  cases n with
  | zero => omega
  | succ n =>
    have ht : 2*(r:ℝ) < (n:ℝ)+1 := by exact_mod_cast hr
    have hb := H_pos (n+1) r
    have hg : 0 < (n:ℝ)+1-2*r := by linarith
    obtain ⟨h1,h2⟩ := deficit_bounds n r hr
    unfold deficit at h1 h2
    unfold flipProb
    rw [Nat.add_sub_cancel, Nat.cast_succ]
    constructor
    · rw [div_sub_div _ _ (by positivity) hg.ne', div_le_div_iff₀ (by positivity) hb]
      nlinarith [mul_pos hg hb]
    · rw [div_le_div_iff₀ hb (by positivity)]
      linarith
