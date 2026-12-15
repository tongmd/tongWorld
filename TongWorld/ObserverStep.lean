import TongWorld.ObserverExtension

/-!
# Purification of a finite rectangular loss table

A repeated row type can use a common vector of readouts, and a repeated
column type can then use a common state. Neither replacement raises the
sample loss. Moving to the population weights costs at most the sum of
the two marginal total variation distances.
-/

noncomputable section
open scoped Classical
namespace TongWorld.ObserverExtension

variable {A B I J D : Type*} [Fintype I] [Fintype J]

/-- Normalized count of occurrences of a type in a finite sample. -/
def freq (u : I → A) (a : A) : ℝ :=
  (∑ i, if u i = a then (1:ℝ) else 0) / Fintype.card I

theorem freq_nonneg (u : I → A) (a : A) : 0 ≤ freq u a :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)

variable [Fintype A] [Fintype B]

theorem freq_sum (u : I → A) (f : A → ℝ) :
    (∑ a, freq u a * f a) = (∑ i, f (u i)) / Fintype.card I := by
  simp only [freq, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem freq_sum_one [Nonempty I] (u : I → A) : ∑ a, freq u a = 1 := by
  have hi : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [nsmul_eq_mul, hi] using freq_sum u (fun _ => 1)

/-- Pulling a table back along the sampled types gives the product of the
two empirical frequency measures. -/
theorem freq_product (u : I → A) (v : J → B) (f : A → B → ℝ) :
    (∑ a, ∑ b, freq u a * freq v b * f a b) =
      avg (fun i j => f (u i) (v j)) := by
  simp_rw [mul_assoc, ← Finset.mul_sum, freq_sum v]
  rw [freq_sum u, ← Finset.sum_div, avg]
  ring

private theorem finite_tv (p w f : A → ℝ) (hp : ∑ a, p a = 1) (hw : ∑ a, w a = 1)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    (∑ a, p a * f a) ≤ (∑ a, w a * f a) + (∑ a, |p a - w a|) / 2 := by
  have h (a : A) : 2 * (p a * f a - w a * f a) ≤ p a - w a + |p a - w a| := by
    rcases le_total (p a) (w a) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [mul_le_mul_of_nonneg_right h (hf a).1]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [mul_le_mul_of_nonneg_left (hf a).2 (sub_nonneg.mpr h)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ => h a
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hp, hw] at hs
  linarith

private theorem product_tv (p p' : A → ℝ) (q q' : B → ℝ) (f : A → B → ℝ)
    (hp' : ∀ a, 0 ≤ p' a) (hq : ∀ b, 0 ≤ q b)
    (hp1 : ∑ a, p a = 1) (hp1' : ∑ a, p' a = 1)
    (hq1 : ∑ b, q b = 1) (hq1' : ∑ b, q' b = 1)
    (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ 1) :
    (∑ a, ∑ b, p a * q b * f a b) ≤ (∑ a, ∑ b, p' a * q' b * f a b) +
      (∑ a, |p a - p' a|) / 2 + (∑ b, |q b - q' b|) / 2 := by
  have hmem (a) : 0 ≤ ∑ b, q b * f a b ∧ (∑ b, q b * f a b) ≤ 1 :=
    ⟨Finset.sum_nonneg fun b _ => mul_nonneg (hq b) (hf a b).1,
      (Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (hq b) (hf a b).2).trans_eq hq1⟩
  have ha := finite_tv p p' _ hp1 hp1' hmem
  have hb := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (finite_tv q q' (f a) hq1 hq1' (hf a)) (hp' a)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1', one_mul] at hb
  simp only [mul_assoc, ← Finset.mul_sum]
  linarith only [ha, hb]

variable [Nonempty I] [Nonempty J]

/-- The error of replacing both type laws is at most the sum of their
total variation distances, uniformly over tables taking values in [0,1]. -/
theorem freq_product_error (p : A → ℝ) (q : B → ℝ) (u : I → A) (v : J → B)
    (f : A → B → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ b, q b = 1)
    (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ 1) :
    |(∑ a, ∑ b, p a * q b * f a b) - avg (fun i j => f (u i) (v j))| ≤
      (∑ a, |p a - freq u a|) / 2 + (∑ b, |q b - freq v b|) / 2 := by
  rw [← freq_product, abs_sub_le_iff]
  constructor
  · have h := product_tv p (freq u) q (freq v) f (freq_nonneg u) hq hp1 (freq_sum_one u)
      hq1 (freq_sum_one v) hf
    linarith
  · have h := product_tv (freq u) p (freq v) q f hp (freq_nonneg v) (freq_sum_one u) hp1
      (freq_sum_one v) hq1 hf
    simp_rw [abs_sub_comm (freq u _) _, abs_sub_comm (freq v _) _] at h
    linarith

variable [Fintype D] [Nonempty D]
    (K : Type*) [Fintype K] [Nonempty K] (P : A → B → D → ℝ)

omit [Fintype A] [Fintype B] [Nonempty I] [Nonempty J] in
/-- A common readout vector for each row type, then a common label for
each column type, can only decrease the empirical loss. -/
theorem step_unsplit (u : I → A) (v : J → B) (w : Code I J K D) :
    ∃ (s : B → K) (g : A → K → D),
      avg (fun i j => P (u i) (v j) (g (u i) (s (v j)))) ≤
        risk (fun L d => L d) (fun i j => P (u i) (v j)) w := by
  let row (a : A) (t : K → D) := ∑ j, P a (v j) (t (w.label j))
  have hrow (a : A) : ∃ t, ∀ t', row a t ≤ row a t' := by
    obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ (row a) Finset.univ_nonempty
    exact ⟨t, fun t' => ht t' (Finset.mem_univ _)⟩
  choose g hg using hrow
  let col (b : B) (k : K) := ∑ i, P (u i) b (g (u i) k)
  have hcol (b : B) : ∃ k, ∀ k', col b k ≤ col b k' := by
    obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (col b) Finset.univ_nonempty
    exact ⟨k, fun k' => hk k' (Finset.mem_univ _)⟩
  choose s hs using hcol
  refine ⟨s, g, div_le_div_of_nonneg_right ?_ (by positivity)⟩
  calc
    _ ≤ ∑ i, ∑ j, P (u i) (v j) (g (u i) (w.label j)) := by
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset I))]
      exact Finset.sum_le_sum fun j _ => hs (v j) (w.label j)
    _ ≤ _ := Finset.sum_le_sum fun i _ => hg (u i) (w.table i)

variable (p : A → ℝ) (q : B → ℝ) (u : I → A) (v : J → B)
    (hP : ∀ a b d, 0 ≤ P a b d ∧ P a b d ≤ 1)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ b, q b = 1)

include hP hp hq hp1 hq1

/-- A deterministic type-level observer attains the sample optimum up to
the two marginal total variation errors. -/
theorem step_purification_tv :
    ∃ (s : B → K) (g : A → K → D),
      (∑ a, ∑ b, p a * q b * P a b (g a (s b))) ≤
        optimum (fun L d => L d) (fun i j => P (u i) (v j)) K +
          (∑ a, |p a - freq u a|) / 2 + (∑ b, |q b - freq v b|) / 2 := by
  let cost (z : (J → K) × (I → K → D)) :=
    risk (fun L d => L d) (fun i j => P (u i) (v j)) (Code.mk z.1 z.2)
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  have hmin : cost z ≤ optimum (fun L d => L d) (fun i j => P (u i) (v j)) K :=
    le_optimum _ _ fun w => hz (w.label, w.table) (Finset.mem_univ _)
  obtain ⟨s,g,hsg⟩ := step_unsplit K P u v (Code.mk z.1 z.2)
  have hopt := hsg.trans hmin
  have htv := (abs_le.mp (freq_product_error p q u v (fun a b => P a b (g a (s b)))
    hp hq hp1 hq1 (fun a b => hP a b _))).2
  refine ⟨s,g,?_⟩
  linarith only [hopt, htv]

/-- A version with the full marginal L¹ errors. -/
theorem step_purification :
    ∃ (s : B → K) (g : A → K → D),
      (∑ a, ∑ b, p a * q b * P a b (g a (s b))) ≤
        optimum (fun L d => L d) (fun i j => P (u i) (v j)) K +
          (∑ a, |p a - freq u a|) + ∑ b, |q b - freq v b| := by
  obtain ⟨s,g,h⟩ := step_purification_tv K P p q u v hP hp hq hp1 hq1
  refine ⟨s,g,h.trans (add_le_add (add_le_add le_rfl ?_) ?_)⟩
  · exact half_le_self (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · exact half_le_self (Finset.sum_nonneg fun _ _ => abs_nonneg _)

end TongWorld.ObserverExtension
end
