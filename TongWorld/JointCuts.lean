import TongWorld.InverseCuts
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simultaneous separation by one mixture of cuts

A unit budget can realize the reciprocal minimum price for each pair
separately. A common mixture has a smaller worst-pair guarantee once there
are at least three sites. The sharp bound follows by counting the pairs
separated by a single cut and averaging uniformly over balanced cuts.
-/

namespace TongWorld.InverseCuts
open scoped Classical
noncomputable section

variable {V C : Type*} [Fintype C] (K : Family V C) (f a : C → ℝ)

/-- Fraction of the individually attainable separation reached by one mixture. -/
def fraction (i j : V) : ℝ := bill (split K i j) a / radius K f i j

theorem fraction_unit (i j : V) :
    fraction K (fun _ => 1) a i j = bill (split K i j) a := by
  by_cases hij : i = j
  · subst j
    simp [fraction, bill, split]
  obtain ⟨_, _, he⟩ := witness K (fun _ => 1) hij
  simp [fraction, radius, he]

/-- Each separated pair costs at least its own minimum separating price. -/
theorem fraction_le_bill (ha : ∀ c, 0 ≤ a c) (i j : V) :
    fraction K f a i j ≤ bill (split K i j) (fun c => a c * f c) := by
  rw [fraction, radius, div_inv_eq_mul, bill, bill, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases h : K.bit c i ≠ K.bit c j
  · simpa [split, h] using mul_le_mul_of_nonneg_left (strength_le K f h) (ha c)
  · simp [split, h]

/-- One binary cut separates at most two sides of a triangle. -/
theorem three_pair_sum_le (hf : ∀ c, 0 < f c) (ha : ∀ c, 0 ≤ a c) (i j k : V) :
    fraction K f a i j + fraction K f a j k + fraction K f a k i ≤ 2 * bill f a := by
  refine le_trans (add_le_add (add_le_add (fraction_le_bill K f a ha i j)
    (fraction_le_bill K f a ha j k)) (fraction_le_bill K f a ha k i)) ?_
  simp only [bill, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h := mul_nonneg (ha c) (hf c).le
  unfold split
  cases K.bit c i <;> cases K.bit c j <;> cases K.bit c k <;> norm_num <;> linarith

/-- A single unit-budget mixture attains at most two thirds of the
individual optimum on at least one pair of any three distinct sites. -/
theorem three_pair_bound (hf : ∀ c, 0 < f c) (ha : ∀ c, 0 ≤ a c)
    (hb : bill f a ≤ 1) (i j k : V) :
    min (fraction K f a i j) (min (fraction K f a j k) (fraction K f a k i)) ≤ 2/3 := by
  by_contra! h
  rw [lt_min_iff, lt_min_iff] at h
  linarith [three_pair_sum_le K f a hf ha i j k, h.1, h.2.1, h.2.2]

/-- One cut isolates each of the three sites. -/
def threeCuts : Family (Fin 3) (Fin 3) where
  bit c i := decide (c = i)
  separates i j hij := ⟨i, by simp [hij]⟩

theorem three_pair_sharp :
    bill (fun _ : Fin 3 => 1) (fun _ => 1/3) = 1 ∧
    ∀ i j : Fin 3, i ≠ j → fraction threeCuts (fun _ => 1) (fun _ => 1/3) i j = 2/3 := by
  constructor
  · norm_num [bill]
  intro i j hij
  rw [fraction_unit, bill]
  have h (c : Fin 3) :
      1/3 * split threeCuts i j c =
        (if c = i then (1:ℝ)/3 else 0) + (if c = j then (1:ℝ)/3 else 0) := by
    by_cases hi : c = i
    · subst c
      simp [split, threeCuts, hij]
    · by_cases hj : c = j <;> simp [split, threeCuts, hi, hj, hij.symm]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  norm_num

/-- Maximum number of separated unordered pairs divided by all unordered pairs. -/
def balancedBound (n : ℕ) : ℝ := ((n^2 / 4 : ℕ) : ℝ) / (n.choose 2 : ℝ)

section Finite
variable [Fintype V]

/-- Size of the side labelled true. -/
def sideSize (c : C) : ℕ := (Finset.univ.filter fun i => K.bit c i = true).card

omit [Fintype C] in
private theorem split_sum (c : C) :
    (∑ i, ∑ j, split K i j c) =
      2 * (sideSize K c : ℝ) * ((Fintype.card V : ℝ) - sideSize K c) := by
  let x (i : V) : ℝ := if K.bit c i then 1 else 0
  have hx : ∑ i, x i = (sideSize K c : ℝ) := by simp [x, sideSize]
  have hy : ∑ i, (1 - x i) = (Fintype.card V : ℝ) - sideSize K c := by
    rw [Finset.sum_sub_distrib, hx]
    simp
  have hs (i j : V) : split K i j c = x i * (1 - x j) + (1 - x i) * x j := by
    unfold x split
    cases K.bit c i <;> cases K.bit c j <;> norm_num
  simp_rw [hs, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hx, hy]
  ring

/-- An exact count of all ordered separations contributed by a mixture. -/
theorem separation_sum :
    (∑ i, ∑ j, bill (split K i j) a) =
      ∑ c, a c * (2 * (sideSize K c : ℝ) * ((Fintype.card V : ℝ) - sideSize K c)) := by
  unfold bill
  calc
    _ = ∑ i, ∑ c, ∑ j, a c * split K i j c :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ i, ∑ j, a c * split K i j c := Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, split_sum]

private theorem pair_product_le {n k : ℕ} (hk : k ≤ n) :
    2 * (k : ℝ) * ((n : ℝ) - k) ≤ 2 * ((n^2 / 4 : ℕ) : ℝ) := by
  have h : k * (n - k) ≤ n^2 / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have hr : (k : ℝ) * ((n - k : ℕ) : ℝ) * 4 ≤ (n : ℝ)^2 := by
      rw [Nat.cast_sub hk]
      nlinarith [sq_nonneg ((n : ℝ) - 2 * k)]
    exact_mod_cast hr
  rw [mul_assoc, ← Nat.cast_sub hk, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

theorem fraction_sum_bound (hf : ∀ c, 0 < f c) (ha : ∀ c, 0 ≤ a c) :
    (∑ i, ∑ j, fraction K f a i j) ≤ 2 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) * bill f a := by
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    fraction_le_bill K f a ha i j) ?_
  rw [separation_sum, bill, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [mul_comm (a c * f c)]
  exact mul_le_mul_of_nonneg_right (pair_product_le (Finset.card_le_univ _))
    (mul_nonneg (ha c) (hf c).le)

private theorem off_diag_sum (V : Type*) [Fintype V] (r : ℝ) :
    (∑ i : V, ∑ j : V, if j = i then (0 : ℝ) else r) =
      2 * ((Fintype.card V).choose 2 : ℝ) * r := by
  have h (i j : V) : (if j = i then (0:ℝ) else r) = r - if j = i then r else 0 := by
    split <;> simp
  simp_rw [h, Finset.sum_sub_distrib]
  simp [Nat.cast_choose_two]
  ring

/-- The bound holds for any positive price schedule, even when the cheapest
separating cut is different for every pair. -/
theorem joint_bound (hn : 2 ≤ Fintype.card V) (hf : ∀ c, 0 < f c) (ha : ∀ c, 0 ≤ a c)
    (hb : bill f a ≤ 1) :
    ∃ i j : V, i ≠ j ∧ fraction K f a i j ≤ balancedBound (Fintype.card V) := by
  by_contra! h
  let r := balancedBound (Fintype.card V)
  have hw (i j : V) : (if j = i then (0 : ℝ) else r) ≤ fraction K f a i j := by
    split
    · subst j
      simp [fraction]
    · rename_i e
      exact (h i j (Ne.symm e)).le
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hn
  have hs : (∑ i : V, ∑ j : V, if j = i then (0 : ℝ) else r) <
      ∑ i, ∑ j, fraction K f a i j := by
    refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hw i j)
      ⟨u, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => hw u j)
        ⟨v, Finset.mem_univ _, ?_⟩⟩
    rw [if_neg huv.symm]
    exact h u v huv
  have hpos : 0 < ((Fintype.card V).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [off_diag_sum] at hs
  unfold r balancedBound at hs
  rw [mul_assoc, mul_div_cancel₀ _ hpos.ne'] at hs
  exact (not_lt_of_ge ((fraction_sum_bound K f a hf ha).trans
    (mul_le_of_le_one_right (by positivity) hb))) hs

end Finite

private theorem pair_perm {i j u v : V} (hij : i ≠ j) (huv : u ≠ v) :
    ∃ σ : Equiv.Perm V, σ i = u ∧ σ j = v := by
  let τ := Equiv.swap i u
  have h : τ i = u := Equiv.swap_apply_left _ _
  have h' : u ≠ τ j := h ▸ τ.injective.ne hij
  refine ⟨τ.trans (Equiv.swap (τ j) v), ?_, ?_⟩
  · rw [Equiv.trans_apply, h, Equiv.swap_apply_of_ne_of_ne h' huv]
  · exact Equiv.swap_apply_left _ _

private theorem half_product (n : ℕ) : n / 2 * (n - n / 2) = n ^ 2 / 4 := by
  rcases (show n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 by omega) with h | h
  · rw [show n - n / 2 = n / 2 by omega]
    symm
    apply Nat.div_eq_of_lt_le <;> nlinarith [congrArg (fun k : ℕ => k ^ 2) h]
  · rw [show n - n / 2 = n / 2 + 1 by omega]
    symm
    apply Nat.div_eq_of_lt_le <;> nlinarith [congrArg (fun k : ℕ => k ^ 2) h]

section Balanced
variable [Fintype V]

/-- A uniform permutation of a fixed half-set gives a uniform balanced cut. -/
def balancedCuts (S : Finset V) (hs : S.card = Fintype.card V / 2)
    (hn : 2 ≤ Fintype.card V) : Family V (Equiv.Perm V) where
  bit σ i := decide (σ i ∈ S)
  separates i j hij := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_not_mem_of_card_lt_card
      (show S.card < (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega)
    obtain ⟨σ,h₁,h₂⟩ := pair_perm hij (show u ≠ v from fun h => hv (h ▸ hu))
    exact ⟨σ, by simp [h₁, h₂, hu, hv]⟩

variable (S : Finset V) (hs : S.card = Fintype.card V / 2) (hn : 2 ≤ Fintype.card V)

theorem balanced_side_size (σ : Equiv.Perm V) :
    sideSize (balancedCuts S hs hn) σ = Fintype.card V / 2 := by
  rw [sideSize, Finset.card_filter]
  simp only [balancedCuts, decide_eq_true_eq]
  rw [Equiv.sum_comp σ (fun i => if i ∈ S then (1:ℕ) else 0)]
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]

/-- Equal weights on the balanced cuts indexed by permutations. -/
def permWeight (V : Type*) [Fintype V] (_ : Equiv.Perm V) : ℝ :=
  (Fintype.card (Equiv.Perm V) : ℝ)⁻¹

theorem permWeight_bill (V : Type*) [Fintype V] :
    bill (fun _ => 1) (permWeight V) = 1 := by
  have h : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [bill, permWeight, h]

private theorem balanced_pair_invariant {i j u v : V} (hij : i ≠ j) (huv : u ≠ v) :
    bill (split (balancedCuts S hs hn) i j) (permWeight V) =
      bill (split (balancedCuts S hs hn) u v) (permWeight V) := by
  obtain ⟨σ, h₁, h₂⟩ := pair_perm huv hij
  apply Fintype.sum_equiv (Equiv.mulRight σ)
  intro π
  simp [permWeight, split, balancedCuts, Equiv.Perm.mul_apply, h₁, h₂]

/-- All pairs receive the sharp fraction simultaneously under unit prices. -/
theorem balanced_pair_eq {i j : V} (hij : i ≠ j) :
    fraction (balancedCuts S hs hn) (fun _ => 1) (permWeight V) i j =
      balancedBound (Fintype.card V) := by
  let B := balancedCuts S hs hn
  let r := bill (split B i j) (permWeight V)
  have h (u v : V) : bill (split B u v) (permWeight V) = if v = u then 0 else r := by
    split
    · subst v
      simp [bill, split]
    · rename_i hne
      exact balanced_pair_invariant S hs hn (Ne.symm hne) hij
  have hcount (σ : Equiv.Perm V) :
      2 * (sideSize B σ : ℝ) * ((Fintype.card V : ℝ) - sideSize B σ) =
        2 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) := by
    rw [show sideSize B σ = _ from balanced_side_size S hs hn σ,
      mul_assoc, ← Nat.cast_sub (Nat.div_le_self _ 2), ← Nat.cast_mul, half_product]
  have hsum : ∑ σ, permWeight V σ = 1 := by simpa [bill] using permWeight_bill V
  have ht := separation_sum B (permWeight V)
  simp_rw [h, hcount] at ht
  rw [off_diag_sum, ← Finset.sum_mul, hsum, one_mul] at ht
  rw [fraction_unit, balancedBound]
  have hpos : 0 < ((Fintype.card V).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  apply (eq_div_iff hpos.ne').mpr
  change r * _ = _
  linarith

/-- Every finite site set with at least two elements admits a balanced family
and a uniform feasible mixture attaining the upper bound on every pair. -/
theorem balanced_attained (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    ∃ B : Family V (Equiv.Perm V), (∀ σ, sideSize B σ = Fintype.card V / 2) ∧
      (∀ σ, 0 ≤ permWeight V σ) ∧ bill (fun _ => 1) (permWeight V) = 1 ∧
      ∀ i j : V, i ≠ j →
        fraction B (fun _ => 1) (permWeight V) i j = balancedBound (Fintype.card V) := by
  obtain ⟨S, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (show Fintype.card V / 2 ≤ Finset.univ.card by rw [Finset.card_univ]; omega)
  exact ⟨balancedCuts S hs hn, balanced_side_size S hs hn, fun _ => by
    unfold permWeight
    positivity, permWeight_bill V, fun _ _ hij => balanced_pair_eq S hs hn hij⟩

end Balanced
end
end TongWorld.InverseCuts
