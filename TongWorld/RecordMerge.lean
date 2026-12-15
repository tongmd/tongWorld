import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Merging two endpoint records

An observer sees the endpoints of two independent uniform group elements
at a common origin. A fair, hidden coin determines the order of composition.
A decoder knows the action but receives only the two endpoints.

The exact and quantitative statements below concern the uniform experiment.
They require neither a bound on generating-word lengths nor a mixing theorem.
-/

namespace TongWorld.RecordMerge

variable {G X : Type*} [Group G] [MulAction G X]

/-- Correct for both values of the hidden coin, for every pair of operations. -/
def Exact (G : Type*) [Group G] [MulAction G X] (o : X) (D : X → X → X) : Prop :=
  ∀ g h : G, D (g • o) (h • o) = (g * h) • o ∧ D (g • o) (h • o) = (h * g) • o

/-- For a faithful transitive action, commuting operations are determined by one endpoint. -/
theorem endpoint_bijective_of_commutative [FaithfulSMul G X] (o : X)
    (reach : Function.Surjective (fun g : G => g • o))
    (comm : ∀ g h : G, g * h = h * g) :
    Function.Bijective (fun g : G => g • o) := by
  refine ⟨?_, reach⟩
  intro g h he
  change g • o = h • o at he
  apply eq_of_smul_eq_smul (α := X)
  intro x
  obtain ⟨k, rfl⟩ := reach x
  change g • k • o = h • k • o
  rw [← mul_smul, ← mul_smul, comm g k, comm h k, mul_smul, mul_smul, he]

/-- A single calibration works at every initial state, and the resulting table is unique. -/
theorem unique_merge_of_commutative [FaithfulSMul G X] (o : X)
    (reach : Function.Surjective (fun g : G => g • o))
    (comm : ∀ g h : G, g * h = h * g) :
    ∃! D : X → X → X, Exact G o D ∧ ∀ (g : G) (x : X), D (g • o) x = g • x := by
  let e := Equiv.ofBijective _ (endpoint_bijective_of_commutative o reach comm)
  let D : X → X → X := fun u x => e.symm u • x
  have hd (g : G) (x : X) : D (g • o) x = g • x := by
    change e.symm (e g) • x = _
    rw [e.symm_apply_apply]
  refine ⟨D, ⟨?_, hd⟩, ?_⟩
  · intro g h
    rw [hd, ← mul_smul, comm g h]
    exact ⟨rfl, rfl⟩
  · intro E hE
    funext x y
    obtain ⟨g, rfl⟩ := reach x
    exact (hE.2 g y).trans (hd g y).symm

/-- An unordered endpoint decoder exists exactly for abelian transformation groups. -/
theorem exact_merge_iff_commutative [FaithfulSMul G X] (o : X)
    (reach : Function.Surjective (fun g : G => g • o)) :
    (∃ D, Exact G o D) ↔ ∀ g h : G, g * h = h * g := by
  constructor
  · rintro ⟨D, hd⟩ g h
    have transfer (a : G) (x : X) : D (a • o) x = a • x := by
      obtain ⟨k, rfl⟩ := reach x
      exact (hd a k).1.trans (mul_smul a k o)
    have inj : Function.Injective (fun a : G => a • o) := by
      intro a b he
      change a • o = b • o at he
      apply eq_of_smul_eq_smul (α := X)
      intro x
      rw [← transfer, ← transfer b, he]
    exact inj ((hd g h).1.symm.trans (hd g h).2)
  · intro hc
    obtain ⟨D, hd, _⟩ := unique_merge_of_commutative o reach hc
    exact ⟨D, hd.1⟩

noncomputable section

open scoped Classical

/-- The uniform finite mean, with exact rational arithmetic. -/
def mean [Fintype G] (f : G → ℚ) : ℚ := (∑ g, f g) / Fintype.card G

/-- Indicator of a successful prediction or comparison. -/
def hit (p : Prop) : ℚ := if p then 1 else 0

variable [Fintype G]

private theorem mean_const (G : Type*) [Group G] [Fintype G] (r : ℚ) :
    mean (fun _ : G => r) = r := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, hn, mul_div_cancel_left₀]

private theorem mean_mono {f g : G → ℚ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

omit [Group G] in
private theorem mean_add (f g : G → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

private theorem mean_right (f : G → ℚ) (a : G) :
    mean (fun x => f (x*a)) = mean f := by
  unfold mean
  rw [show (∑ x, f (x*a)) = ∑ x, f x from Equiv.sum_comp (Equiv.mulRight a) f]

omit [Group G] in
private theorem mean_swap (f : G → G → ℚ) :
    mean (fun h => mean (fun g => f g h)) = mean (fun g => mean (fun h => f g h)) := by
  simp only [mean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

/-- A proper multiplicatively closed subset occupies at most half of the group. -/
private theorem half_of_closed (P : G → Prop)
    (mul : ∀ g h, P g → P h → P (g*h)) {a : G} (ha : ¬ P a) :
    mean (fun g => hit (P g)) ≤ 1/2 := by
  let f := fun g => hit (P g)
  have disj (g : G) : f g + f (g*a) ≤ 1 := by
    by_cases hg : P g
    · have hga : ¬P (g*a) := by
        intro hx
        let L : Subtype P → Subtype P := fun h => ⟨g*h.1, mul g h.1 hg h.2⟩
        have hi : Function.Injective L := fun _ _ e =>
          Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
        obtain ⟨h, he⟩ := Finite.surjective_of_injective hi ⟨g*a,hx⟩
        have he' : h.1 = a := mul_left_cancel (congrArg Subtype.val he)
        exact ha (he' ▸ h.2)
      simp [f, hit, hg, hga]
    · by_cases hga : P (g*a) <;> simp [f, hit, hg, hga]
  have hm := mean_mono disj
  rw [mean_add, mean_right, mean_const] at hm
  change mean f ≤ _
  linarith

/-- Probability of agreement of the two orders in the regular action. -/
def commutingChance (G : Type*) [Group G] [Fintype G] : ℚ :=
  mean fun h : G => mean fun g : G => hit (g*h = h*g)

omit [Fintype G] in
private theorem commute_mul_right (a g h : G) (hg : g*a = a*g) (hh : h*a = a*h) :
    g*h*a = a*(g*h) := by rw [mul_assoc, hh, ← mul_assoc, hg, mul_assoc]

/-- The five-eighths bound. Translate the center by a noncentral element
inside its centralizer, then bound each proper centralizer by one half. -/
theorem noncommuting_five_eighths {a b : G} (hab : a*b ≠ b*a) :
    commutingChance G ≤ 5/8 := by
  let C := fun h : G => ∀ g : G, g*h = h*g
  let z := fun h => hit (C h)
  have ha : ¬ C a := fun e => hab (e b).symm
  have hcenter : mean z ≤ 1/4 := by
    have hh := half_of_closed (fun g => g*a = a*g) (commute_mul_right a)
      (show ¬ b*a = a*b from Ne.symm hab)
    have disj (g : G) : z g + z (g*a) ≤ hit (g*a = a*g) := by
      by_cases h : C g
      · have hga : ¬ C (g*a) := by
          intro he
          apply ha
          intro k
          have hk := he k
          rw [← mul_assoc, h k, mul_assoc, mul_assoc] at hk
          exact mul_left_cancel hk
        simp only [z, hit, if_pos h, if_neg hga, if_pos (h a).symm, add_zero, le_refl]
      · by_cases hga : C (g*a)
        · have he : g*a = a*g := by
            apply mul_right_cancel (b := a)
            rw [mul_assoc a g a]
            exact (hga a).symm
          simp only [z, hit, if_neg h, if_pos hga, if_pos he, zero_add, le_refl]
        · simp [z, hit, h, hga]; split <;> norm_num
    have hm := mean_mono disj
    rw [mean_add, mean_right] at hm
    linarith
  have point (h : G) : (mean fun g : G => hit (g*h = h*g)) +
      (mean fun g : G => hit (g*h = h*g)) ≤ 1 + z h := by
    by_cases hc : C h
    · simp [z, hit, hc, show ∀ g, g*h = h*g from hc, mean_const]
    · obtain ⟨k,hk⟩ := not_forall.mp hc
      have hm := half_of_closed (fun g => g*h = h*g) (commute_mul_right h) hk
      simp only [z, hit, if_neg hc]
      unfold hit at hm
      linarith
  have hm := mean_mono point
  rw [mean_add, mean_add, mean_const] at hm
  unfold commutingChance
  linarith

/-- Success probability when the observer is told to predict the first operation
applied to the second endpoint. -/
def orderedScore (G : Type*) [Group G] [Fintype G] [MulAction G X]
    (o : X) (D : X → X → X) : ℚ :=
  mean fun h : G => mean fun g : G => hit (D (g • o) (h • o) = (g*h) • o)

/-- Success probability with a fair hidden order. -/
def score (G : Type*) [Group G] [Fintype G] [MulAction G X]
    (o : X) (D : X → X → X) : ℚ :=
  (orderedScore G o D + orderedScore G o (fun x y => D y x))/2

/-- With a nontrivial stabilizer even revealing the order cannot bring
the best accuracy above three quarters. -/
theorem ordered_nonregular [FaithfulSMul G X] (o : X)
    (reach : Function.Surjective (fun g : G => g • o))
    (bad : ¬Function.Injective (fun g : G => g • o)) (D : X → X → X) :
    orderedScore G o D ≤ 3/4 := by
  let P := fun h : G => ∀ k : G, k • o = o → k • (h • o) = h • o
  have closed (g h : G) (hg : P g) (hh : P h) : P (g*h) := by
    intro k hk
    have hx : (g⁻¹*k*g) • o = o := by
      rw [mul_smul, mul_smul, hg k hk, inv_smul_smul]
    have hy := congrArg (fun x : X => g • x) (hh _ hx)
    simpa only [mul_smul, smul_inv_smul] using hy
  have missing : ¬∀ g : G, P g := by
    intro all
    apply bad
    intro g h he
    change g • o = h • o at he
    apply eq_of_smul_eq_smul (α := X)
    intro x
    obtain ⟨k, rfl⟩ := reach x
    have hx : (h⁻¹*g) • o = o := by rw [mul_smul, he, inv_smul_smul]
    have hy := congrArg (fun x : X => h • x) (all k _ hx)
    simpa only [mul_smul, smul_inv_smul] using hy
  obtain ⟨b,hb⟩ := not_forall.mp missing
  have hP := half_of_closed P closed hb
  let f := fun (h g : G) => hit (D (g • o) (h • o) = (g*h) • o)
  have row (h : G) : mean (f h) + mean (f h) ≤ 1 + hit (P h) := by
    by_cases hc : P h
    · have hu : mean (f h) ≤ mean (fun _ : G => (1 : ℚ)) := by
        apply mean_mono
        intro g
        unfold f hit
        split <;> norm_num
      rw [mean_const] at hu
      simp only [hit, if_pos hc]
      linarith
    · simp only [hit, if_neg hc]
      simp only [P, not_forall, _root_.not_imp] at hc
      obtain ⟨a, ha, hmove⟩ := hc
      have disj (g : G) : f h g + f h (g*a) ≤ 1 := by
        have hn : (g*h) • o ≠ (g*a*h) • o := by
          intro e
          apply hmove
          have he := congrArg (fun x : X => g⁻¹ • x) e.symm
          simpa only [mul_smul, inv_smul_smul] using he
        unfold f hit
        rw [mul_smul g a o, ha]
        by_cases e : D (g • o) (h • o) = (g*h) • o
        · simp [e, hn]
        · rw [if_neg e]
          split <;> norm_num
      have hm := mean_mono disj
      rw [mean_add, mean_right, mean_const] at hm
      linarith
  have hm := mean_mono row
  rw [mean_add, mean_add, mean_const] at hm
  change (mean fun h => mean (f h)) ≤ _
  linarith

theorem nonregular_bound [FaithfulSMul G X] (o : X)
    (reach : Function.Surjective (fun g : G => g • o))
    (bad : ¬Function.Injective (fun g : G => g • o)) (D : X → X → X) :
    score G o D ≤ 3/4 := by
  unfold score
  linarith [ordered_nonregular o reach bad D, ordered_nonregular o reach bad (fun x y => D y x)]

private theorem score_formula (G : Type*) [Group G] [Fintype G] [MulAction G X]
    (o : X) (D : X → X → X) :
    score G o D = (mean fun h : G => mean fun g : G =>
      hit (D (g • o) (h • o) = (g*h) • o) + hit (D (g • o) (h • o) = (h*g) • o))/2 := by
  unfold score orderedScore
  simp_rw [mean_add]
  rw [mean_swap (fun g h : G => hit (D (g • o) (h • o) = (h*g) • o))]

/-- In a regular action, predicting the first order is optimal. -/
theorem regular_optimum (o : X) (reg : Function.Bijective (fun g : G => g • o)) :
    IsGreatest (Set.range (score G o)) ((1 + commutingChance G)/2) := by
  constructor
  · let e := Equiv.ofBijective _ reg
    let D : X → X → X := fun u x => e.symm u • x
    have hd (g h : G) : D (g • o) (h • o) = (g*h) • o := by
      change e.symm (e g) • (h • o) = _
      rw [e.symm_apply_apply, mul_smul]
    have iff (a b : G) : a • o = b • o ↔ a = b := reg.1.eq_iff
    refine ⟨D, ?_⟩
    rw [score_formula]
    simp only [hd, iff, hit, if_true, mean_add, mean_const, commutingChance]
  · rintro _ ⟨D,rfl⟩
    have pt (h g : G) :
        hit (D (g • o) (h • o) = (g*h) • o) + hit (D (g • o) (h • o) = (h*g) • o) ≤
        1 + hit (g*h = h*g) := by
      by_cases e : D (g • o) (h • o) = (g*h) • o
      · have iff (a b : G) : a • o = b • o ↔ a = b := reg.1.eq_iff
        simp [hit, e, iff]
      · simp only [hit, if_neg e]
        split <;> split <;> norm_num
    have hm := mean_mono fun h => mean_mono (pt h)
    simp_rw [mean_add, mean_const] at hm
    rw [score_formula]
    simp_rw [mean_add]
    exact div_le_div_of_nonneg_right hm (by norm_num)

/-- Uniform gap for any nonabelian transitive permutation group. -/
theorem noncommutative_bound [FaithfulSMul G X] (o : X)
    (reach : Function.Surjective (fun g : G => g • o))
    {a b : G} (hab : a*b ≠ b*a) (D : X → X → X) :
    score G o D ≤ 13/16 := by
  by_cases hi : Function.Injective (fun g : G => g • o)
  · have h := (regular_optimum o ⟨hi,reach⟩).2 (Set.mem_range_self D)
    linarith [noncommuting_five_eighths hab]
  · linarith [nonregular_bound o reach hi D]

/-- The optimal score is one exactly for abelian transitive permutation groups. -/
theorem perfect_iff_commutative [FaithfulSMul G X] (o : X)
    (reach : Function.Surjective (fun g : G => g • o)) :
    IsGreatest (Set.range (score G o)) 1 ↔ ∀ g h : G, g*h = h*g := by
  constructor
  · rintro ⟨⟨D,hd⟩,_⟩ a b
    by_contra hab
    linarith [noncommutative_bound o reach hab D]
  · intro hc
    have h := regular_optimum o (endpoint_bijective_of_commutative o reach hc)
    have hx : commutingChance G = 1 := by
      unfold commutingChance
      simp only [hit, if_pos (hc _ _), mean_const]
    rw [hx, show ((1:ℚ)+1)/2 = 1 by norm_num] at h
    exact h


/-- The eight symmetries of a square have forty commuting pairs out of sixty-four. -/
theorem square_commuting_chance : commutingChance (DihedralGroup 4) = 5/8 := by
  have hcount : (∑ h : DihedralGroup 4, ∑ g : DihedralGroup 4,
      if g*h = h*g then (1 : ℕ) else 0) = 40 := by decide +kernel
  have representation (g h : DihedralGroup 4) :
      hit (g*h = h*g) = (Nat.cast (if g*h = h*g then 1 else 0) : ℚ) := by
    by_cases he : g*h = h*g <;> simp only [hit, he, if_true, if_false, Nat.cast_zero, Nat.cast_one]
  simp only [commutingChance, mean, representation, div_eq_mul_inv, ← Finset.sum_mul,
    ← Nat.cast_sum, hcount, DihedralGroup.card]
  norm_num

/-- On the square symmetry group acting on itself, the nonabelian bound is sharp. -/
theorem sharp_noncommutative_bound :
    (∃ g h : DihedralGroup 4, g*h ≠ h*g) ∧
    IsGreatest (Set.range (score (DihedralGroup 4) (1 : DihedralGroup 4))) (13/16) := by
  constructor
  · exact ⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide +kernel⟩
  · have reg : Function.Bijective (fun g : DihedralGroup 4 => g • (1 : DihedralGroup 4)) := by
      simpa only [smul_eq_mul, mul_one] using (Function.bijective_id (α := DihedralGroup 4))
    have h := regular_optimum (1 : DihedralGroup 4) reg
    rw [square_commuting_chance, show ((1:ℚ) + 5/8)/2 = 13/16 by norm_num] at h
    exact h


/-- The finite prediction theorem, with an attained optimum even for a nonregular action. -/
theorem merge_gap [FaithfulSMul G X] (o : X)
    (reach : Function.Surjective (fun g : G => g • o)) :
    ∃ s : ℚ, IsGreatest (Set.range (score G o)) s ∧
      (s = 1 ↔ ∀ g h : G, g*h = h*g) ∧
      ((∃ a b : G, a*b ≠ b*a) → s ≤ 13/16) ∧
      (¬Function.Injective (fun g : G => g • o) → s ≤ 3/4) := by
  letI : Fintype X := Fintype.ofSurjective _ reach
  letI : Nonempty X := ⟨o⟩
  obtain ⟨D, _, hD⟩ := Finset.exists_max_image Finset.univ (score G o) Finset.univ_nonempty
  have hmax : IsGreatest (Set.range (score G o)) (score G o D) := by
    refine ⟨⟨D, rfl⟩, ?_⟩
    rintro _ ⟨E, rfl⟩
    exact hD E (Finset.mem_univ _)
  refine ⟨_, hmax, ?_, ?_, fun hi => nonregular_bound o reach hi D⟩
  · rw [← perfect_iff_commutative o reach]
    exact ⟨fun e => e ▸ hmax, fun h => hmax.unique h⟩
  · rintro ⟨a, b, hab⟩
    exact noncommutative_bound o reach hab D

end

end TongWorld.RecordMerge
