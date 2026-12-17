import Selection.Ball

/-! Cylinder probabilities are ratios of completion counts. A true entry
in the list denotes a mismatch relative to the chosen orientation. -/
open Finset Filter Real
open scoped Topology
noncomputable section
namespace Selection

variable {δ : ℝ} {m r : ℕ → ℕ}

lemma flip_limit (hd' : δ < 1/2) (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n => (r n:ℝ)/m n) atTop (𝓝 δ)) :
    Tendsto (fun n => flipProb (m n) (r n)) atTop (𝓝 δ) := by
  have hn := hm.eventually (eventually_gt_atTop 0)
  have hg := ((tendsto_const_nhds (x := (1:ℝ))).sub (hr.const_mul 2)).pos_mul_atTop
    (by linarith) (tendsto_natCast_atTop_atTop.comp hm)
  have ht : Tendsto (fun n => (m n:ℝ) - 2*r n) atTop atTop := by
    apply hg.congr'
    filter_upwards [hn] with n h
    simp only [Function.comp_def]
    field_simp
  have he : ∀ᶠ n in atTop, 2*r n < m n := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n h
    exact_mod_cast sub_pos.mp h
  have hl := hr.sub ht.inv_tendsto_atTop
  simp only [sub_zero, ← one_div] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    (he.mono fun _ h => (flip_bounds h).1) (he.mono fun _ h => (flip_bounds h).2)

lemma shrink (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n => (r n:ℝ)/m n) atTop (𝓝 δ)) (b : Bool) :
    Tendsto (fun n => ((r n - b.toNat:ℕ):ℝ)/(m n - 1 : ℕ)) atTop (𝓝 δ) := by
  have hinv := invN.comp hm
  have hl := hr.sub hinv
  simp only [sub_zero, Function.comp_def] at hl hinv
  have h : Tendsto (fun n => ((r n - b.toNat:ℕ):ℝ)/m n) atTop (𝓝 δ) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    · filter_upwards with n
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [sub_le_iff_le_add]
      exact_mod_cast (show r n ≤ r n - b.toNat + 1 by cases b <;> simp; omega)
    · filter_upwards with n
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.sub_le _ _
  have hu := h.div ((tendsto_const_nhds (x := (1:ℝ))).sub hinv) (by norm_num)
  simp only [sub_zero, div_one] at hu
  apply hu.congr'
  filter_upwards [hm.eventually (eventually_gt_atTop 1)] with n hn
  rw [Nat.cast_sub (by omega : 1 ≤ m n), Nat.cast_one]
  have h1 : (1:ℝ) < m n := by exact_mod_cast hn
  have h2 : (m n:ℝ)-1 ≠ 0 := by linarith
  field_simp

def errors : List Bool → ℕ
  | [] => 0
  | b::w => b.toNat + errors w

def cylinder (n r : ℕ) (w : List Bool) : ℝ :=
  H (n - w.length) (r+1-errors w) / H n (r+1)

def iid (δ : ℝ) : List Bool → ℝ
  | [] => 1
  | b::w => (if b then δ else 1-δ) * iid δ w

lemma conditional_step (n r : ℕ) (b : Bool) (w : List Bool) :
    cylinder (n+1) r (b::w) =
      (if b then flipProb (n+1) r else 1-flipProb (n+1) r) *
        cylinder n (r-b.toNat) w := by
  have h := (H_pos (n+1) r).ne'
  have h' := (H_pos n r).ne'
  cases b with
  | false =>
    simp only [cylinder, errors, Bool.toNat_false, zero_add, List.length_cons,
      Nat.add_sub_add_right, Nat.sub_zero, Bool.false_eq_true, if_false, flipProb]
    rw [split_ball] at h ⊢
    field_simp
    ring
  | true =>
    cases r with
    | zero => simp [cylinder, errors, flipProb]
    | succ r =>
      simp only [cylinder, errors, Bool.toNat_true, List.length_cons,
        Nat.add_sub_add_right, Nat.add_sub_cancel, if_true, flipProb]
      rw [show r+1+1-(1+errors w) = r+1-errors w by omega]
      have hp := (H_pos n r).ne'
      rw [div_mul_div_comm, mul_comm (H (n+1) _), mul_div_mul_left _ _ hp]

lemma cylinder_limit (hd' : δ < 1/2) (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n => (r n:ℝ)/m n) atTop (𝓝 δ)) (w : List Bool) :
    Tendsto (fun n => cylinder (m n) (r n) w) atTop (𝓝 (iid δ w)) := by
  induction w generalizing m r with
  | nil =>
    simp only [cylinder, iid, errors, List.length_nil, Nat.sub_zero, div_self (H_pos _ _).ne']
    exact tendsto_const_nhds
  | cons b w ih =>
    have ht : Tendsto (fun n => m n - 1) atTop atTop := by
      apply tendsto_atTop.2
      intro i
      filter_upwards [hm.eventually (eventually_ge_atTop (i+1))] with n hn
      omega
    have hh := ih (r := fun n => r n - b.toNat) ht (shrink hm hr b)
    have hf := flip_limit hd' hm hr
    have hb : Tendsto (fun n => if b then flipProb (m n) (r n) else 1-flipProb (m n) (r n))
        atTop (𝓝 (if b then δ else 1-δ)) := by
      cases b
      · exact (tendsto_const_nhds (x := (1:ℝ))).sub hf
      · exact hf
    apply (hb.mul hh).congr'
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
    simpa only [Nat.sub_add_cancel hn] using (conditional_step (m n-1) (r n) b w).symm

def mixture (f : List Bool → ℝ) (w : List Bool) := (f w + f (w.map Bool.not)) / 2

theorem word_limit (hd : 0 ≤ δ) (hd' : δ < 1/2) (w : List Bool) :
    Tendsto (fun n => mixture (cylinder n (radius δ n)) w) atTop (𝓝 (mixture (iid δ) w)) :=
  ((cylinder_limit hd' tendsto_id (rad_frac hd) w).add
    (cylinder_limit hd' tendsto_id (rad_frac hd) (w.map Bool.not))).div_const 2

def tv (l : ℕ) (p q : List Bool → ℝ) :=
  (∑ w : Fin l → Bool, |p (List.ofFn w) - q (List.ofFn w)|) / 2

theorem one_bit_tv (hd : 0 ≤ δ) (hd' : δ < 1/2) (l : ℕ) :
    Tendsto (fun n => tv l (mixture (cylinder n (radius δ n))) (mixture (iid δ))) atTop (𝓝 0) := by
  unfold tv
  have h (w : Fin l → Bool) (_ : w ∈ univ) :=
    ((word_limit hd hd' (List.ofFn w)).sub
      (tendsto_const_nhds (x := mixture (iid δ) (List.ofFn w)))).abs
  simpa only [sub_self, abs_zero, sum_const_zero, zero_div] using
    (tendsto_finset_sum univ h).div_const 2

def productMean (p : List Bool → ℝ) :=
  p [true,true] + p [false,false] - p [true,false] - p [false,true]

theorem pair_limit (hd : 0 ≤ δ) (hd' : δ < 1/2) :
    Tendsto (fun n => productMean (mixture (cylinder n (radius δ n)))) atTop (𝓝 ((1-2*δ)^2)) := by
  have h := (((word_limit hd hd' [true,true]).add (word_limit hd hd' [false,false])).sub
    (word_limit hd hd' [true,false])).sub (word_limit hd hd' [false,true])
  have he : productMean (mixture (iid δ)) = (1-2*δ)^2 := by
    simp [productMean, mixture, iid]
    ring
  rw [← he]
  exact h
