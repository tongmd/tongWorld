import TongWorld.RecordMerge
import TongWorld.TemporalPosterior
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Repeatability of a merge with a hidden order

A joint law for the orbit pair is conditioned on the first target. Two
independent draws from the fair-order mixture are compared. We transfer
the joint total variation bound through this conditioning and recover
the multi-round posterior estimate. Here we take the mixing bound as an input.
LazyOrbitMixing proves it for the walk used in LazyRecordTest.
-/

namespace TongWorld.RecordTest

open TongWorld.RecordMerge
open TongWorld.TemporalSelection
open scoped Classical
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem avg_const (X : Type*) [Fintype X] [Nonempty X] (c : ℚ) :
    mean (fun _ : X => c) = c := by
  have hp : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, hp, mul_div_cancel_left₀]

private theorem avg_le {f g : X → ℚ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem avg_add (f g : X → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

private theorem avg_div (f : X → ℚ) (c : ℚ) :
    mean (fun x => f x / c) = mean f / c := by
  simp only [mean, ← Finset.sum_div]
  ring

private theorem avg_swap (f : X → Y → ℚ) :
    mean (fun i => mean (fun j => f i j)) = mean (fun j => mean (fun i => f i j)) := by
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

private theorem sum_avg (f : X → Y → ℚ) :
    (∑ x, mean (fun y => f x y)) = mean (fun y => ∑ x, f x y) := by
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem avg_perm (e : X ≃ X) (f : X → ℚ) :
    mean (fun i => f (e i)) = mean f := by
  unfold mean
  rw [Equiv.sum_comp]

def IsLaw (p : X → ℚ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The arguments of a pair law are the second endpoint v, the required
first endpoint u and the predicted value y. -/
abbrev PairLaw (X : Type*) := X → X → X → ℚ

def mass (P : PairLaw X) (v u : X) := ∑ y, P v u y

def IsJoint (P : PairLaw X) : Prop :=
  (∀ v u y, 0 ≤ P v u y) ∧ ∀ v, ∑ u, mass P v u = 1

def cond (P : PairLaw X) (v u y : X) : ℚ := P v u y / mass P v u

def fair (P : PairLaw X) (u v y : X) : ℚ := (cond P v u y + cond P u v y)/2

def agreement (P : PairLaw X) : ℚ :=
  mean fun v => mean fun u => ∑ y, (fair P u v y)^2

def jointTV (P Q : PairLaw X) (v : X) : ℚ :=
  (∑ u, ∑ y, |P v u y - Q v u y|)/2

private theorem cond_law {P : PairLaw X} (hp : IsJoint P)
    {v u : X} (hm : 0 < mass P v u) : IsLaw (cond P v u) := by
  exact ⟨fun y => div_nonneg (hp.1 v u y) hm.le, by
    unfold cond
    rw [← Finset.sum_div]
    exact div_self hm.ne'⟩

private theorem fair_law {P : PairLaw X} (hp : IsJoint P)
    (hm : ∀ v u, 0 < mass P v u) (u v : X) : IsLaw (fair P u v) := by
  have a := cond_law hp (hm v u)
  have b := cond_law hp (hm u v)
  exact ⟨fun i => div_nonneg (add_nonneg (a.1 i) (b.1 i)) (by norm_num), by
    simp only [fair, ← Finset.sum_div, Finset.sum_add_distrib, a.2, b.2]; norm_num⟩

section Ideal

variable {G : Type*} [Group G] [Fintype G] [MulAction G X]

/-- The image of a uniform group element under simultaneous evaluation. -/
def ideal (G : Type*) [Group G] [Fintype G] [MulAction G X] (o : X) : PairLaw X :=
  fun v u y => mean fun g : G => hit (g • o = u) * hit (g • v = y)

theorem endpoint_uniform (o : X) (reach : Function.Surjective (fun g : G => g • o))
    (f : X → ℚ) : mean (fun g : G => f (g • o)) = mean f := by
  letI : Nonempty X := ⟨o⟩
  have hc (x : X) : mean (fun g : G => f (g • x)) = mean (fun g : G => f (g • o)) := by
    obtain ⟨h,rfl⟩ := reach x
    simpa only [Equiv.coe_mulRight, mul_smul] using
      avg_perm (Equiv.mulRight h) (fun g : G => f (g • o))
  have hp (g : G) : mean (fun x : X => f (g • x)) = mean f :=
    avg_perm (MulAction.toPerm g) f
  have e := avg_swap (fun (x : X) (g : G) => f (g • x))
  simpa only [hc,hp,avg_const] using e

theorem ideal_mass (o : X) (reach : Function.Surjective (fun g : G => g • o)) (v u : X) :
    mass (ideal G o) v u = 1 / Fintype.card X := by
  unfold mass ideal
  rw [sum_avg]
  have hs (g : G) : (∑ y, hit (g • o = u) * hit (g • v = y)) = hit (g • o = u) := by
    rw [← Finset.mul_sum]
    simp [hit]
  simp_rw [hs]
  rw [endpoint_uniform o reach (fun x => hit (x = u))]
  simp [mean,hit]

theorem ideal_law (o : X) (reach : Function.Surjective (fun g : G => g • o)) :
    IsJoint (ideal G o) := by
  letI : Nonempty X := ⟨o⟩
  constructor
  · intro v u y
    unfold ideal mean
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro g _
    unfold hit
    split_ifs <;> norm_num
  · intro v
    simp_rw [ideal_mass o reach]
    have hp : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hp]

private theorem ordered_score_uniform (o : X)
    (reach : Function.Surjective (fun g : G => g • o)) (D : X → X → X) :
    orderedScore G o D = mean fun v => mean fun u => cond (ideal G o) v u (D u v) := by
  letI : Nonempty X := ⟨o⟩
  have point (v : X) : (mean fun u => cond (ideal G o) v u (D u v)) =
      mean (fun g : G => hit (D (g • o) v = g • v)) := by
    have hx : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold cond
    simp_rw [ideal_mass o reach]
    rw [mean, ← Finset.sum_div, one_div, div_inv_eq_mul, mul_div_cancel_right₀ _ hx]
    unfold ideal
    rw [sum_avg]
    congr 1
    funext g
    rw [Finset.sum_eq_single (g • o)]
    · simp [hit,eq_comm]
    · intro u _ h
      simp [hit, Ne.symm h]
    · simp
  simp_rw [point]
  unfold orderedScore
  simp_rw [mul_smul]
  exact endpoint_uniform o reach (fun v => mean (fun g : G => hit (D (g • o) v = g • v)))

theorem score_identity (o : X) (reach : Function.Surjective (fun g : G => g • o))
    (D : X → X → X) :
    score G o D = mean fun v => mean fun u => fair (ideal G o) u v (D u v) := by
  unfold score fair
  rw [ordered_score_uniform o reach, ordered_score_uniform o reach]
  simp_rw [avg_div,avg_add]
  rw [avg_swap (fun u v => cond (ideal G o) u v (D u v))]

/-- An ideal repeatability test is bounded by an attainable deterministic score. -/
theorem agreement_le_decoder (o : X) (reach : Function.Surjective (fun g : G => g • o)) :
    ∃ D, agreement (ideal G o) ≤ score G o D := by
  letI : Nonempty X := ⟨o⟩
  let P := ideal G o
  have hm (u v : X) : ∃ y, ∀ z, fair P u v z ≤ fair P u v y := by
    obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (fair P u v) Finset.univ_nonempty
    exact ⟨y,fun z => hy z (Finset.mem_univ _)⟩
  choose D hD using hm
  refine ⟨D,?_⟩
  rw [score_identity o reach]
  apply avg_le
  intro v
  apply avg_le
  intro u
  have hl := fair_law (ideal_law o reach) (fun v u => by rw [ideal_mass o reach]; positivity) u v
  calc
    _ ≤ ∑ y, fair P u v y * fair P u v (D u v) :=
      Finset.sum_le_sum fun y _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hD u v y) (hl.1 y)
    _ = _ := by rw [← Finset.sum_mul]; exact (congrArg (· * fair P u v (D u v)) hl.2).trans (one_mul _)

end Ideal


section Stability

variable {P Q : PairLaw X}

private theorem mass_shift (P Q : PairLaw X) (v u : X) :
    |mass P v u - mass Q v u| ≤ ∑ y, |P v u y - Q v u y| := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- A pointwise first-coordinate loss is bounded by the joint TV distance. -/
theorem marginal_difference (hp : IsJoint P) (hq : IsJoint Q) (v u : X) :
    |mass P v u - mass Q v u| ≤ jointTV P Q v := by
  let d := fun j => mass P v j - mass Q v j
  have hz : ∑ j, d j = 0 := by
    simp only [d,Finset.sum_sub_distrib,hp.2,hq.2,sub_self]
  have hi : u ∈ Finset.univ := Finset.mem_univ u
  have hs : ∑ j ∈ Finset.univ.erase u, d j = -d u := by
    rw [← Finset.sum_erase_add _ _ hi] at hz
    linarith
  have hl := Finset.abs_sum_le_sum_abs d (Finset.univ.erase u)
  rw [hs,abs_neg] at hl
  have hu : |d u| * 2 ≤ ∑ j, |d j| := by
    rw [← Finset.sum_erase_add _ _ hi]
    linarith
  exact (le_div_iff₀ (by norm_num : (0:ℚ) < 2)).mpr
    (hu.trans (Finset.sum_le_sum fun j _ => mass_shift P Q v j))

def rowError (P Q : PairLaw X) (v u : X) : ℚ :=
  ∑ y, |cond P v u y - cond Q v u y|

private theorem scaled_error (hq : IsJoint Q) {v u : X}
    (hpv : 0 < mass P v u) (hqv : 0 < mass Q v u) :
    mass P v u * rowError P Q v u ≤ 2 * ∑ y, |P v u y - Q v u y| := by
  have hc := cond_law hq hqv
  have pt (y : X) : mass P v u * |cond P v u y - cond Q v u y| ≤
      |P v u y - Q v u y| + |mass P v u - mass Q v u| * cond Q v u y := by
    rw [← abs_of_pos hpv, ← abs_mul, abs_of_pos hpv]
    rw [show mass P v u * (cond P v u y - cond Q v u y) =
      (P v u y - Q v u y) - (mass P v u - mass Q v u) * cond Q v u y by
        have a : mass P v u * cond P v u y = P v u y := mul_div_cancel₀ _ hpv.ne'
        have b : mass Q v u * cond Q v u y = Q v u y := mul_div_cancel₀ _ hqv.ne'
        linarith]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hc.1 y)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => pt y)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hc.2, mul_one] at hsum
  unfold rowError
  linarith [mass_shift P Q v u]

/-- Under the uniform target marginal, mean conditional TV is at most twice
the joint TV. This controls rejection sampling averaged over target slips. -/
theorem conditional_tv (hq : IsJoint Q)
    (hunif : ∀ v u, mass P v u = 1 / Fintype.card X)
    (hpos : ∀ v u, 0 < mass Q v u) (v : X) :
    mean (fun u => rowError P Q v u / 2) ≤ 2 * jointTV P Q v := by
  letI : Nonempty X := ⟨v⟩
  have pt (u : X) := scaled_error (P := P) hq
    (show 0 < mass P v u by rw [hunif]; positivity) (hpos v u)
  simp_rw [hunif] at pt
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun u _ => pt u)
  rw [← Finset.mul_sum, ← Finset.mul_sum, one_div, inv_mul_eq_div] at hs
  rw [avg_div,mean,jointTV]
  linarith

private theorem atom_le {p : X → ℚ} (h : IsLaw p) (y : X) : p y ≤ 1 :=
  (Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ y)).trans_eq h.2

/-- For two independent repeats, the collision probability changes by
at most the ℓ¹ difference of the one-draw laws. -/
theorem collision_stability {p q : X → ℚ} (hp : IsLaw p) (hq : IsLaw q) :
    (∑ y, (q y)^2) ≤ (∑ y, (p y)^2) + ∑ y, |p y - q y| := by
  have pt (y : X) : (q y)^2 - (p y)^2 - (q y - p y) ≤ |p y - q y| := by
    have h : |1 - p y - q y| ≤ 1 :=
      abs_le.mpr ⟨by linarith [atom_le hp y, atom_le hq y],by linarith [hp.1 y,hq.1 y]⟩
    rw [show (q y)^2 - (p y)^2 - (q y - p y) =
      (p y - q y) * (1 - p y - q y) by ring]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => pt y)
  simp only [Finset.sum_sub_distrib,hp.2,hq.2] at hs
  linarith

theorem agreement_stability (hp : IsJoint P) (hq : IsJoint Q)
    (hunif : ∀ v u, mass P v u = 1 / Fintype.card X)
    (hpos : ∀ v u, 0 < mass Q v u) {δ : ℚ}
    (htv : ∀ v, jointTV P Q v ≤ δ) [Nonempty X] :
    agreement Q ≤ agreement P + 4*δ := by
  have hpm (v u : X) : 0 < mass P v u := by rw [hunif]; positivity
  have pt (u v : X) : (∑ y, (fair Q u v y)^2) ≤
      (∑ y, (fair P u v y)^2) + (rowError P Q v u + rowError P Q u v)/2 := by
    refine (collision_stability (fair_law hp hpm u v) (fair_law hq hpos u v)).trans ?_
    apply add_le_add_left
    unfold rowError
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_le_sum
    intro y _
    unfold fair
    rw [show (cond P v u y + cond P u v y)/2 - (cond Q v u y + cond Q u v y)/2 =
      ((cond P v u y - cond Q v u y) + (cond P u v y - cond Q u v y))/2 by ring,
      abs_div, abs_of_pos (by norm_num : (0:ℚ)<2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have upper (v : X) : mean (fun u => rowError P Q v u) ≤ 4*δ := by
    have hh := conditional_tv hq hunif hpos v
    rw [avg_div] at hh
    linarith [htv v]
  have hl := avg_le upper
  rw [avg_const] at hl
  have hh := avg_le (fun v => avg_le (fun u => pt u v))
  simp only [avg_div, avg_add] at hh
  rw [avg_swap (fun v u => rowError P Q u v)] at hh
  unfold agreement
  linarith

end Stability


section Quantitative

variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [FaithfulSMul G X]

/-- Each output must be the result of a single realizable operation acting
on both tracked states. This is automatic for a law on button words. -/
def Supported (G : Type*) [Group G] [MulAction G X] (o : X) (Q : PairLaw X) : Prop :=
  ∀ v u y, Q v u y ≠ 0 → ∃ g : G, g • o = u ∧ g • v = y

theorem agreement_nonneg (Q : PairLaw X) : 0 ≤ agreement Q := by
  unfold agreement mean
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro v _
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

omit [FaithfulSMul G X] in
theorem acceptance_lower (o : X) (reach : Function.Surjective (fun g : G => g • o))
    {Q : PairLaw X} (hq : IsJoint Q) {δ : ℚ}
    (htv : ∀ v, jointTV (ideal G o) Q v ≤ δ) (v u : X) :
    1 / (Fintype.card X : ℚ) - δ ≤ mass Q v u := by
  have h := (marginal_difference (ideal_law o reach) hq v u).trans (htv v)
  rw [ideal_mass o reach] at h
  linarith [(abs_le.mp h).2]

omit [Fintype G] in
theorem commuting_agreement (o : X) (reach : Function.Surjective (fun g : G => g • o))
    (comm : ∀ g h : G, g*h = h*g) {Q : PairLaw X}
    (hq : IsJoint Q) (hpos : ∀ v u, 0 < mass Q v u) (hs : Supported G o Q) :
    agreement Q = 1 := by
  letI : Nonempty X := ⟨o⟩
  obtain ⟨D,hD⟩ := (exact_merge_iff_commutative o reach).mpr comm
  have point (u v : X) : (∑ y, (fair Q u v y)^2) = 1 := by
    have hz (y : X) (hy : y ≠ D u v) : fair Q u v y = 0 := by
      have hl : Q v u y = 0 := by
        by_contra hne
        obtain ⟨g,rfl,rfl⟩ := hs _ _ _ hne
        obtain ⟨h,rfl⟩ := reach v
        exact hy ((mul_smul g h o).symm.trans (hD g h).1.symm)
      have hr : Q u v y = 0 := by
        by_contra hne
        obtain ⟨h,rfl,rfl⟩ := hs _ _ _ hne
        obtain ⟨g,rfl⟩ := reach u
        exact hy ((mul_smul h g o).symm.trans (hD g h).2.symm)
      simp [fair,cond,hl,hr]
    have hsum := (fair_law hq hpos u v).2
    rw [Finset.sum_eq_single_of_mem (D u v) (Finset.mem_univ _) (fun y _ => hz y)] at hsum
    rw [Finset.sum_eq_single_of_mem (D u v) (Finset.mem_univ _)
      (fun y _ he => by rw [hz _ he]; norm_num), hsum, one_pow]
  simp only [agreement,point,avg_const]

/-- The orbit-pair law may be approximate. Its TV error is amplified by at
most four in the probability of two identical conditional outputs. -/
theorem noncommuting_agreement (o : X) (reach : Function.Surjective (fun g : G => g • o))
    {a b : G} (hab : a*b ≠ b*a) {Q : PairLaw X} (hq : IsJoint Q) {δ : ℚ}
    (hδ : δ < 1 / (Fintype.card X : ℚ)) (htv : ∀ v, jointTV (ideal G o) Q v ≤ δ) :
    agreement Q ≤ 13/16 + 4*δ := by
  letI : Nonempty X := ⟨o⟩
  have hpos (v u : X) := (sub_pos.mpr hδ).trans_le (acceptance_lower o reach hq htv v u)
  obtain ⟨D,hD⟩ := agreement_le_decoder o reach
  have h := agreement_stability (ideal_law o reach) hq (ideal_mass o reach) hpos htv
  linarith [noncommutative_bound o reach hab D]

/-- One-round test at the prescribed TV tolerance. -/
theorem one_round_bound (o : X) (reach : Function.Surjective (fun g : G => g • o))
    {a b : G} (hab : a*b ≠ b*a) {Q : PairLaw X} (hq : IsJoint Q)
    (htv : ∀ v, jointTV (ideal G o) Q v ≤ 1 / (128 * Fintype.card X : ℚ)) :
    agreement Q ≤ 27/32 := by
  letI : Nonempty X := ⟨o⟩
  have hc : (1:ℚ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hd : 1 / (128 * Fintype.card X : ℚ) < 1 / Fintype.card X :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hb : 1 / (128 * Fintype.card X : ℚ) ≤ 1/128 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith [noncommuting_agreement o reach hab hq hd htv]

end Quantitative


/-- For each fixed pair of targets the two trials have independent outputs,
including independent draws of the order. -/
theorem independent_outputs (Q : PairLaw X) :
    agreement Q = mean fun v => mean fun u =>
      ∑ a, ∑ b, if a = b then fair Q u v a * fair Q u v b else 0 := by
  simp [agreement, sq]

section WordLaw

variable {G : Type*} [Group G] [MulAction G X]

/-- A law on words induces a simultaneous pair law. Multiple words can
implement the same group element. -/
def orbitLaw (o : X) (eval : Y → G) (q : Y → ℚ) : PairLaw X :=
  fun v u y => ∑ w, q w * hit (eval w • o = u) * hit (eval w • v = y)

omit [Fintype X] in
theorem orbitLaw_supported (o : X) (eval : Y → G) (q : Y → ℚ) :
    Supported G o (orbitLaw o eval q) := by
  intro v u y h
  by_contra hn
  apply h
  unfold orbitLaw
  apply Finset.sum_eq_zero
  intro w _
  by_cases he : eval w • o = u
  · have hm : eval w • v ≠ y := fun hv => hn ⟨eval w,he,hv⟩
    simp [hit,hm]
  · simp [hit,he]

theorem orbitLaw_joint (o : X) (eval : Y → G) {q : Y → ℚ} (hq : IsLaw q) :
    IsJoint (orbitLaw o eval q) := by
  constructor
  · intro v u y
    apply Finset.sum_nonneg
    intro w _
    unfold hit
    split_ifs <;> simp [hq.1 w]
  · intro v
    unfold mass orbitLaw
    have hs (u : X) :
        (∑ y, ∑ w, q w * hit (eval w • o = u) * hit (eval w • v = y)) =
        ∑ w, q w * hit (eval w • o = u) := by
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum,hit]
    simp_rw [hs]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,hit,hq.2]

end WordLaw

section Posterior

variable {W : Type*} [Fintype W] (G : W → Type*) [∀ w, Group (G w)] [∀ w, Fintype (G w)]
    [∀ w, MulAction (G w) X] [∀ w, FaithfulSMul (G w) X]

def commutingWorld (w : W) : Prop := ∀ a b : G w, a*b = b*a

def passRate (Q : W → PairLaw X) (w : W) : ℝ := agreement (Q w)

/-- Given an actual finite prior, and joint pair laws from supported operations,
the posterior noncommuting mass falls geometrically after independent rounds.
The transformation group is allowed to depend on the world. -/
theorem posterior_bound (o : X)
    (reach : ∀ w, Function.Surjective (fun g : G w => g • o)) (Q : W → PairLaw X)
    (hq : ∀ w, IsJoint (Q w)) (hs : ∀ w, Supported (G w) o (Q w))
    (htv : ∀ w v, jointTV (ideal (G w) o) (Q w) v ≤ 1 / (128 * Fintype.card X : ℚ))
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1)
    (ha : 0 < priorMass μ (commutingWorld G)) (M : ℕ) :
    0 ≤ 1 - worldPosterior μ (passRate Q) (commutingWorld G) M ∧
    1 - worldPosterior μ (passRate Q) (commutingWorld G) M ≤
      ((1 - priorMass μ (commutingWorld G)) / priorMass μ (commutingWorld G)) * (27/32)^M := by
  letI : Nonempty X := ⟨o⟩
  have hc : (1:ℚ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hd : 1 / (128 * Fintype.card X : ℚ) < 1 / Fintype.card X :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hpos (w : W) (v u : X) :=
    (sub_pos.mpr hd).trans_le (acceptance_lower o (reach w) (hq w) (htv w) v u)
  have hg (w : W) (h : commutingWorld G w) : passRate Q w = 1 := by
    unfold passRate
    rw [commuting_agreement o (reach w) h (hq w) (hpos w) (hs w), Rat.cast_one]
  have hb (w : W) (h : ¬ commutingWorld G w) : passRate Q w ≤ 27/32 := by
    unfold commutingWorld at h
    push_neg at h
    obtain ⟨a,b,hab⟩ := h
    have hh := Rat.cast_le (K := ℝ) |>.mpr (one_round_bound o (reach w) hab (hq w) (htv w))
    norm_num [passRate] at hh ⊢
    exact hh
  have hn (w : W) : 0 ≤ passRate Q w := by
    unfold passRate
    exact_mod_cast agreement_nonneg (Q w)
  have hsplit : priorMass μ (fun w => ¬ commutingWorld G w) =
      1 - priorMass μ (commutingWorld G) := by
    apply eq_sub_of_add_eq
    unfold priorMass
    rw [← Finset.sum_add_distrib, ← hm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : commutingWorld G w <;> simp [h]
  exact hsplit ▸ worldPosterior_deficit μ (passRate Q) (commutingWorld G)
    hμ hn ha (27/32) hg hb M

/-- Specialization to a finite random button-word experiment. Only the TV
guarantee on transported pairs is needed, with no conditional bound supplied. -/
theorem word_test_posterior (o : X)
    (reach : ∀ w, Function.Surjective (fun g : G w => g • o))
    (eval : ∀ w, Y → G w) (q : Y → ℚ) (hq : IsLaw q)
    (htv : ∀ w v, jointTV (ideal (G w) o) (orbitLaw o (eval w) q) v ≤
      1 / (128 * Fintype.card X : ℚ))
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1)
    (ha : 0 < priorMass μ (commutingWorld G)) (M : ℕ) :
    1 - worldPosterior μ (passRate fun w => orbitLaw o (eval w) q) (commutingWorld G) M ≤
      ((1 - priorMass μ (commutingWorld G)) / priorMass μ (commutingWorld G)) * (27/32)^M :=
  (posterior_bound G o reach _ (fun w => orbitLaw_joint o (eval w) hq)
    (fun w => orbitLaw_supported o (eval w) q) htv μ hμ hm ha M).2

end Posterior


end
end TongWorld.RecordTest
