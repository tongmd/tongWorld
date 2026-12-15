import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Sym.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Local lattice geometry and a clock from positive button counts

The ambient distance minimizes the length of an unrestricted signed button
word. A common short-kernel exclusion makes the radius-r chart isometric at
every origin and preserves every internal edge label. Declaring one sign
positive then supplies the clock. No probability law is assumed here.
-/

namespace TongWorld.LocalLatticeClock

open scoped Classical
noncomputable section

variable {d r : ℕ} {A : Type*} [AddCommGroup A]

abbrev Lattice (d : ℕ) := Fin d → ℤ

def length₁ (m : Lattice d) : ℕ := ∑ i, (m i).natAbs

def unitStep (i : Fin d) : Lattice d := fun j => if j = i then 1 else 0

/-- A signed letter names a button and specifies forward or inverse. -/
def step (a : Fin d × Bool) : Lattice d :=
  if a.2 then unitStep a.1 else -unitStep a.1

def net : List (Fin d × Bool) → Lattice d
  | [] => 0
  | a :: w => net w + step a

@[simp] theorem length₁_zero : length₁ (0 : Lattice d) = 0 := by simp [length₁]

@[simp] theorem length₁_neg (m : Lattice d) : length₁ (-m) = length₁ m := by
  simp [length₁]

theorem length₁_add (u v : Lattice d) : length₁ (u + v) ≤ length₁ u + length₁ v := by
  unfold length₁
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le (u i) (v i)

theorem length₁_sub (u v : Lattice d) : length₁ (u - v) ≤ length₁ u + length₁ v := by
  simpa [sub_eq_add_neg] using length₁_add u (-v)

@[simp] theorem length₁_unit (i : Fin d) : length₁ (unitStep i) = 1 := by
  simp [length₁, unitStep, apply_ite Int.natAbs]

@[simp] theorem length₁_step (a : Fin d × Bool) : length₁ (step a) = 1 := by
  unfold step
  split <;> simp

theorem net_shorter (w : List (Fin d × Bool)) : length₁ (net w) ≤ w.length := by
  induction w with
  | nil => simp [net]
  | cons a w ih =>
    rw [net, List.length_cons]
    exact (length₁_add _ _).trans (by rw [length₁_step]; omega)

private theorem peel (m : Lattice d) (i : Fin d) (hi : m i ≠ 0) :
    length₁ (m - step (i, decide (0 < m i))) + 1 = length₁ m := by
  let a := (i, decide (0 < m i))
  have he : ∀ j : Fin d, ((m - step a) j).natAbs + (if j = i then 1 else 0) = (m j).natAbs := by
    intro j
    by_cases h : j = i
    · subst j
      by_cases hm : 0 < m i
      · simp [a, step, unitStep, hm]; omega
      · simp [a, step, unitStep, hm]; omega
    · simp [a, step, unitStep, h, ite_apply]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
  rw [Finset.sum_add_distrib] at hsum
  simpa [length₁, a] using hsum

/-- The signed word metric upstairs agrees with the integer ℓ¹ norm. -/
theorem shortest_word (m : Lattice d) : ∃ w, net w = m ∧ w.length = length₁ m := by
  induction m using (measure (fun m : Lattice d => length₁ m)).wf.induction with
  | h m ih =>
    by_cases hz : m = 0
    · subst m
      exact ⟨[],rfl,length₁_zero.symm⟩
    have hex : ∃ i, m i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨i,hi⟩ := hex
    let a := (i, decide (0 < m i))
    have hlen : length₁ (m - step a) + 1 = length₁ m := peel m i hi
    obtain ⟨w,hw,hl⟩ := ih (m-step a) (show length₁ (m-step a) < length₁ m by omega)
    exact ⟨a::w, by rw [net, hw, sub_add_cancel], by rw [List.length_cons,hl,hlen]⟩

variable (φ : Lattice d →+ A)

/-- No nonzero lattice relation of length at most 4r. -/
def NoShort (φ : Lattice d →+ A) (r : ℕ) : Prop :=
  ∀ m, length₁ m ≤ 4*r → φ m = 0 → m = 0

private theorem word_exists (hs : Function.Surjective φ) (x y : A) :
    ∃ l : ℕ, ∃ w, x + φ (net w) = y ∧ w.length = l := by
  obtain ⟨m,hm⟩ := hs (y-x)
  obtain ⟨w,hw,hl⟩ := shortest_word m
  exact ⟨_,w,by rw [hw,hm,add_sub_cancel],hl⟩

/-- All paths are allowed, even those leaving the chart. -/
def wordDist (hs : Function.Surjective φ) (x y : A) : ℕ :=
  Nat.find (word_exists φ hs x y)

theorem shortest_path (hs : Function.Surjective φ) (x y : A) :
    ∃ w, x + φ (net w) = y ∧ w.length = wordDist φ hs x y :=
  Nat.find_spec (word_exists φ hs x y)

theorem wordDist_le (hs : Function.Surjective φ) (x : A) (m : Lattice d) :
    wordDist φ hs x (x + φ m) ≤ length₁ m := by
  obtain ⟨w,hw,hl⟩ := shortest_word m
  exact Nat.find_min' (word_exists φ hs x _) ⟨w,by rw [hw],hl⟩

theorem short_unique (h : NoShort φ r) {u v : Lattice d}
    (hl : length₁ u + length₁ v ≤ 4*r) (he : φ u = φ v) : u = v := by
  apply sub_eq_zero.mp
  exact h _ ((length₁_sub _ _).trans hl) (by rw [map_sub,he,sub_self])

theorem short_distance (hs : Function.Surjective φ) (h : NoShort φ r)
    (x : A) (m : Lattice d) (hm : length₁ m ≤ 2*r) :
    wordDist φ hs x (x + φ m) = length₁ m := by
  have hu := wordDist_le φ hs x m
  obtain ⟨w, hw, hl⟩ := shortest_path φ hs x (x + φ m)
  have hn := net_shorter w
  have he := short_unique φ h (u := net w) (v := m) (by omega) (add_left_cancel hw)
  rw [he] at hn
  omega

/-- An isometry for the ambient distance, simultaneously valid at all centers. -/
theorem ambient_distance (hs : Function.Surjective φ) (h : NoShort φ r)
    (x : A) (u v : Lattice d) (hu : length₁ u ≤ r) (hv : length₁ v ≤ r) :
    wordDist φ hs (x + φ u) (x + φ v) = length₁ (v-u) := by
  have hl := length₁_sub v u
  have he := short_distance φ hs h (x + φ u) (v-u) (by omega)
  rw [map_sub, add_assoc, add_sub_cancel] at he
  exact he

theorem internal_label (hr : 0 < r) (h : NoShort φ r)
    (x : A) (u v : Lattice d) (hu : length₁ u ≤ r) (hv : length₁ v ≤ r)
    (a : Fin d × Bool) :
    x + φ u + φ (step a) = x + φ v ↔ u + step a = v := by
  rw [add_assoc, ← map_add, add_right_inj]
  have hl := length₁_add u (step a)
  rw [length₁_step] at hl
  exact ⟨short_unique φ h (by omega), congrArg φ⟩

abbrev GridBall (d r : ℕ) := {m : Lattice d // length₁ m ≤ r}

/-- The entire closed ball is covered without duplicate labels. -/
def localChart (hs : Function.Surjective φ) (h : NoShort φ r) (x : A) :
    GridBall d r ≃ {y : A // wordDist φ hs x y ≤ r} := by
  let f : GridBall d r → {y : A // wordDist φ hs x y ≤ r} :=
    fun m => ⟨x + φ m.val, (wordDist_le φ hs x m.val).trans m.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v he
    have hu := u.property
    have hv := v.property
    exact Subtype.ext (short_unique φ h (by omega)
      (add_left_cancel (show x + φ u.val = x + φ v.val from congrArg Subtype.val he)))
  · rintro ⟨y,hy⟩
    obtain ⟨w,hw,hl⟩ := shortest_path φ hs x y
    exact ⟨⟨net w, (net_shorter w).trans (hl ▸ hy)⟩, Subtype.ext hw⟩

@[simp] theorem localChart_apply (hs : Function.Surjective φ) (h : NoShort φ r)
    (x : A) (m : GridBall d r) : (localChart φ hs h x m).val = x + φ m.val := rfl


/-- Counts of positive presses in a word, independent of their order. -/
def counts (w : List (Fin d)) : Lattice d := fun i => (w.count i : ℤ)

@[simp] theorem counts_nil : counts ([] : List (Fin d)) = 0 := by
  funext i
  simp [counts]

theorem counts_cons (i : Fin d) (w : List (Fin d)) :
    counts (i::w) = counts w + unitStep i := by
  funext j
  by_cases he : j = i
  · subst j
    simp [counts, unitStep]
  · simp [counts, unitStep, he, Ne.symm he]

theorem counts_nonneg (w : List (Fin d)) (i : Fin d) : 0 ≤ counts w i :=
  Int.natCast_nonneg _

theorem sum_counts (w : List (Fin d)) : (∑ i, counts w i) = (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [counts_cons, List.length_cons]
    simp [Pi.add_apply, Finset.sum_add_distrib, ih, unitStep]

@[simp] theorem length₁_counts (w : List (Fin d)) : length₁ (counts w) = w.length := by
  apply Int.ofNat_inj.mp
  simpa [counts, length₁] using sum_counts w

theorem positive_word_exists (m : Lattice d) (hm : ∀ i, 0 ≤ m i) :
    ∃ w : List (Fin d), counts w = m := by
  induction m using (measure (fun m : Lattice d => length₁ m)).wf.induction with
  | h m ih =>
    by_cases hz : m = 0
    · exact ⟨[], counts_nil.trans hz.symm⟩
    have hex : ∃ i, m i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨i,hi⟩ := hex
    have hp : 0 < m i := lt_of_le_of_ne (hm i) (Ne.symm hi)
    have hlen := peel m i hi
    simp only [step, decide_eq_true hp, if_true] at hlen
    have ho : ∀ j, 0 ≤ (m - unitStep i) j := by
      intro j
      by_cases he : j = i
      · subst j
        simp [unitStep]; omega
      · simpa [unitStep, he] using hm j
    obtain ⟨w,hw⟩ := ih (m - unitStep i) (show length₁ (m - unitStep i) < length₁ m by omega) ho
    exact ⟨i::w, by rw [counts_cons, hw, sub_add_cancel]⟩

def endpoint (x : A) (w : List (Fin d)) : A := x + φ (counts w)

@[simp] theorem endpoint_nil (x : A) : endpoint φ x [] = x := by simp [endpoint]

theorem endpoint_cons (x : A) (i : Fin d) (w : List (Fin d)) :
    endpoint φ x (i::w) = endpoint φ x w + φ (unitStep i) := by
  simp only [endpoint, counts_cons, map_add, add_assoc]

/-- With both words in range, endpoints recover the complete count vector.
Equality of words is only required up to permutation. -/
theorem endpoint_eq_iff_perm (h : NoShort φ r) (x : A) {u v : List (Fin d)}
    (hu : u.length ≤ r) (hv : v.length ≤ r) :
    endpoint φ x u = endpoint φ x v ↔ u.Perm v := by
  rw [List.perm_iff_count]
  constructor
  · intro he
    have hl : length₁ (counts u) + length₁ (counts v) ≤ 4*r := by simp; omega
    have hc := short_unique φ h hl (add_left_cancel he)
    intro i
    exact Int.ofNat_inj.mp (congrFun hc i)
  · intro hc
    have he : counts u = counts v := funext fun i => congrArg Int.ofNat (hc i)
    rw [endpoint,endpoint,he]

/-- Positive reachability within the remaining step budget is exactly
coordinatewise order on the two count vectors. -/
theorem forward_reach_iff (h : NoShort φ r) (x : A) {u v : List (Fin d)}
    (hv : v.length ≤ r) :
    (∃ w, u.length + w.length ≤ r ∧ endpoint φ (endpoint φ x u) w = endpoint φ x v) ↔
      ∀ i, counts u i ≤ counts v i := by
  constructor
  · rintro ⟨w,hw,he⟩
    rw [endpoint,endpoint,endpoint,add_assoc,← map_add] at he
    have hl := length₁_add (counts u) (counts w)
    simp only [length₁_counts] at hl
    have hc : counts u + counts w = counts v := short_unique φ h (by
      rw [length₁_counts v]; omega) (add_left_cancel he)
    intro i
    rw [← hc, Pi.add_apply]
    exact le_add_of_nonneg_right (counts_nonneg _ _)
  · intro ho
    obtain ⟨w,hw⟩ := positive_word_exists (counts v - counts u) (fun i => sub_nonneg.mpr (ho i))
    have ht := sum_counts w
    rw [hw] at ht
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_counts] at ht
    refine ⟨w, by omega, ?_⟩
    rw [endpoint,endpoint,endpoint, hw, map_sub, add_assoc, add_sub_cancel]

def InCone (x : A) (r : ℕ) (y : A) : Prop :=
  ∃ w, w.length ≤ r ∧ endpoint φ x w = y

/-- Calibration and unit increments are required only on the positive region. -/
def IsClock (x : A) (r : ℕ) (t : A → ℕ) : Prop :=
  t x = 0 ∧ ∀ y, InCone φ x r y → ∀ i, InCone φ x r (y + φ (unitStep i)) →
    t (y + φ (unitStep i)) = t y + 1

theorem clock_reading (x : A) {t : A → ℕ} (ht : IsClock φ x r t)
    (w : List (Fin d)) (hw : w.length ≤ r) : t (endpoint φ x w) = w.length := by
  induction w with
  | nil => rw [endpoint_nil]; exact ht.1
  | cons i w ih =>
    have hw' : w.length ≤ r := by simp only [List.length_cons] at hw; omega
    have hnext : InCone φ x r (endpoint φ x w + φ (unitStep i)) :=
      ⟨i::w,hw,endpoint_cons φ x i w⟩
    rw [endpoint_cons, ht.2 _ ⟨w,hw',rfl⟩ i hnext, ih hw', List.length_cons]

/-- Ambient distance reads the local clock, and every calibrated clock agrees
on all points where it is constrained. -/
theorem local_clock (hs : Function.Surjective φ) (h : NoShort φ r) (hr : 0 < r) (x : A) :
    IsClock φ x r (wordDist φ hs x) ∧
    ∀ t, IsClock φ x r t → ∀ y, InCone φ x r y → t y = wordDist φ hs x y := by
  have reading (w : List (Fin d)) (hw : w.length ≤ r) :
      wordDist φ hs x (endpoint φ x w) = w.length := by
    rw [endpoint, short_distance φ hs h _ _ (by rw [length₁_counts]; omega), length₁_counts]
  constructor
  · refine ⟨by simpa using reading [] (Nat.zero_le _),?_⟩
    rintro _ ⟨w, hw, rfl⟩ i ⟨u,hu,he⟩
    have he' : endpoint φ x (i::w) = endpoint φ x u := (endpoint_cons φ x i w).trans he.symm
    have hc : counts (i::w) = counts u := short_unique φ h
      (by simp only [length₁_counts, List.length_cons]; omega) (add_left_cancel he')
    have hl := congrArg length₁ hc
    simp only [length₁_counts, List.length_cons] at hl
    rw [← he, reading u hu, reading w hw, hl]
  · rintro t ht _ ⟨w,hw,rfl⟩
    rw [clock_reading φ x ht w hw, reading w hw]

/-- Even a single button rules out a globally increasing time in a finite world. -/
theorem no_global_clock [Finite A] {B : Type*} [LinearOrder B] (i : Fin d) (t : A → B) :
    ¬∀ y, t y < t (y + φ (unitStep i)) := by
  letI := Fintype.ofFinite A
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  intro ht
  exact (not_lt_of_ge (hy _ (Finset.mem_univ _))) (ht y)


/-- The whole positive layer is parametrized by multisets of buttons. -/
def timeLayerEquiv (h : NoShort φ r) (x : A) {t : ℕ} (ht : t ≤ r) :
    Sym (Fin d) t ≃ {y : A // ∃ w, w.length = t ∧ endpoint φ x w = y} := by
  let L := fun s : Sym (Fin d) t => s.toMultiset.toList
  have hl (s : Sym (Fin d) t) : (L s).length = t := by
    simpa only [L, Multiset.length_toList] using (Sym.card_coe (s := s))
  let f : Sym (Fin d) t → {y : A // ∃ w, w.length = t ∧ endpoint φ x w = y} :=
    fun s => ⟨endpoint φ x (L s), L s,hl s,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have hp : (L a).Perm (L b) :=
      (endpoint_eq_iff_perm φ h x ((hl a).le.trans ht) ((hl b).le.trans ht)).mp
        (congrArg Subtype.val he)
    apply Sym.ext
    have he' : (↑(L a) : Multiset (Fin d)) = ↑(L b) := Quot.sound hp
    simpa only [L, Multiset.coe_toList] using he'
  · rintro ⟨_,w,hw,rfl⟩
    let s := Sym.mk (↑w : Multiset (Fin d)) (by simpa using hw : (↑w : Multiset (Fin d)).card = t)
    have he : (↑(L s) : Multiset (Fin d)) = ↑w := Multiset.coe_toList _
    refine ⟨s, Subtype.ext ?_⟩
    exact (endpoint_eq_iff_perm φ h x ((hl s).le.trans ht) (hw.le.trans ht)).mpr (Quotient.exact he)

/-- Stars and bars for the number of distinct endpoints at a fixed time. -/
theorem timeLayer_card (h : NoShort φ r) (x : A) {t : ℕ} (ht : t ≤ r) :
    Nat.card {y : A // ∃ w, w.length = t ∧ endpoint φ x w = y} = (d+t-1).choose t := by
  rw [← Nat.card_congr (timeLayerEquiv φ h x ht), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]


private def front (a : ℤ) (m : Lattice d) : Lattice (d+1) :=
  Fin.cons (α := fun _ => ℤ) a m

private def rest (m : Lattice (d+1)) : Lattice d := fun i => m i.succ

private theorem front_rest (m : Lattice (d+1)) : front (m 0) (rest m) = m :=
  Fin.cons_self_tail (α := fun _ => ℤ) m

private theorem front_eq {a b : ℤ} {u v : Lattice d} (h : front a u = front b v) :
    a = b ∧ u = v := by
  constructor
  · simpa [front] using congrFun h 0
  · funext i
    simpa [front] using congrFun h i.succ

private theorem length_front (a : ℤ) (m : Lattice d) :
    length₁ (front a m) = a.natAbs + length₁ m := by
  simp [length₁, Fin.sum_univ_succ, front]

private theorem length_rest (m : Lattice (d+1)) :
    length₁ m = (m 0).natAbs + length₁ (rest m) := by
  rw [← length_front, front_rest]

private def outward (a : ℤ) : ℤ := if 0 ≤ a then a+1 else a-1

private theorem outward_length (a : ℤ) : (outward a).natAbs = a.natAbs + 1 := by
  unfold outward
  split <;> omega

private theorem outward_injective : Function.Injective outward := by
  intro a b he
  unfold outward at he
  split_ifs at he <;> omega

private theorem outward_ne (a : ℤ) : outward a ≠ 0 ∧ outward a ≠ -1 := by
  unfold outward
  split <;> omega

/-- Split the first coordinate at 0 and -1. The remaining coordinates
of that axis are obtained by stepping once away from the origin. -/
private def ballStep (d r : ℕ) :
    GridBall d (r+1) ⊕ GridBall d r ⊕ GridBall (d+1) r → GridBall (d+1) (r+1)
  | .inl u => ⟨front 0 u.val, by rw [length_front]; simpa using u.property⟩
  | .inr (.inl u) => ⟨front (-1) u.val, by
      rw [length_front]
      have hu := u.property
      omega⟩
  | .inr (.inr u) => ⟨front (outward (u.val 0)) (rest u.val), by
      rw [length_front, outward_length]
      have hu := u.property
      rw [length_rest] at hu
      omega⟩

private theorem ballStep_bijective (d r : ℕ) : Function.Bijective (ballStep d r) := by
  constructor
  · rintro (u|u|u) (v|v|v) h
    all_goals
      have he := congrArg Subtype.val h
      simp only [ballStep] at he
      obtain ⟨h₀,h₁⟩ := front_eq he
    · rw [Subtype.ext h₁]
    · omega
    · exact ((outward_ne _).1 h₀.symm).elim
    · omega
    · rw [Subtype.ext h₁]
    · exact ((outward_ne _).2 h₀.symm).elim
    · exact ((outward_ne _).1 h₀).elim
    · exact ((outward_ne _).2 h₀).elim
    · have hu : u.val = v.val := by
        exact (front_rest _).symm.trans (by rw [outward_injective h₀,h₁,front_rest])
      rw [Subtype.ext hu]
  · rintro ⟨m,hm⟩
    rw [length_rest] at hm
    by_cases hz : m 0 = 0
    · refine ⟨.inl ⟨rest m, by omega⟩, Subtype.ext ?_⟩
      change front 0 (rest m) = m
      exact hz ▸ front_rest m
    by_cases hn : m 0 = -1
    · refine ⟨.inr (.inl ⟨rest m, by omega⟩), Subtype.ext ?_⟩
      change front (-1) (rest m) = m
      exact hn ▸ front_rest m
    obtain ⟨b,hb⟩ : ∃ b, outward b = m 0 := by
      by_cases hp : 0 < m 0
      · refine ⟨m 0 - 1,?_⟩
        unfold outward
        split <;> omega
      · refine ⟨m 0 + 1,?_⟩
        unfold outward
        split <;> omega
    have hl : length₁ (front b (rest m)) ≤ r := by
      rw [length_front]
      have h := outward_length b
      rw [hb] at h
      omega
    refine ⟨.inr (.inr ⟨front b (rest m),hl⟩), Subtype.ext ?_⟩
    have htail : rest (front b (rest m)) = rest m := by funext i; simp [rest,front]
    have hfirst : front b (rest m) 0 = b := by simp [front]
    simp only [ballStep, htail, hfirst, hb, front_rest]

private theorem len_zero_eq {m : Lattice d} (hm : length₁ m ≤ 0) : m = 0 := by
  obtain ⟨w,he,hl⟩ := shortest_word m
  have hw := List.eq_nil_of_length_eq_zero (show w.length = 0 by omega)
  rw [← he,hw,net]

private theorem ball_zero_dim (r : ℕ) : Subsingleton (GridBall 0 r) :=
  ⟨fun _ _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩

private theorem ball_zero_radius (d : ℕ) : Subsingleton (GridBall d 0) :=
  ⟨fun u v => Subtype.ext ((len_zero_eq u.property).trans (len_zero_eq v.property).symm)⟩

private theorem ball_finite (d r : ℕ) : Finite (GridBall d r) := by
  induction d generalizing r with
  | zero => letI := ball_zero_dim r; infer_instance
  | succ d ih =>
    induction r with
    | zero => letI := ball_zero_radius (d+1); infer_instance
    | succ r ihr =>
      letI := ih r
      letI := ih (r+1)
      letI := ihr
      exact Finite.of_equiv _ (Equiv.ofBijective _ (ballStep_bijective d r))

private def ballFormula (d r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d+1), 2^j * d.choose j * r.choose j

private theorem ballFormula_inc (d r : ℕ) :
    ballFormula d (r+1) = ballFormula d r +
      ∑ j ∈ Finset.range d, 2^(j+1) * d.choose (j+1) * r.choose j := by
  unfold ballFormula
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => 2^j * d.choose j * r.choose j)]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  simp only [Nat.choose_zero_right, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.choose_succ_succ']
  ring

private theorem ballFormula_step (d r : ℕ) :
    ballFormula (d+1) (r+1) =
      ballFormula d (r+1) + (ballFormula d r + ballFormula (d+1) r) := by
  have he : (∑ j ∈ Finset.range (d+1), 2^(j+1) * (d+1).choose (j+1) * r.choose j)
      = 2 * ballFormula d r +
        ∑ j ∈ Finset.range d, 2^(j+1) * d.choose (j+1) * r.choose j := by
    have hpad : (∑ j ∈ Finset.range d, 2^(j+1) * d.choose (j+1) * r.choose j) =
        ∑ j ∈ Finset.range (d+1), 2^(j+1) * d.choose (j+1) * r.choose j := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : d < d+1)]
      simp
    rw [hpad, ballFormula, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.choose_succ_succ' d j, pow_succ]
    ring
  rw [ballFormula_inc, he, ballFormula_inc d]
  omega

private theorem ball_count (d r : ℕ) : Nat.card (GridBall d r) = ballFormula d r := by
  have hne (d r : ℕ) : Nonempty (GridBall d r) := ⟨⟨0, by simp⟩⟩
  induction d generalizing r with
  | zero =>
    rw [Nat.card_eq_one_iff_unique.mpr ⟨ball_zero_dim _, hne _ _⟩]
    simp [ballFormula]
  | succ d ih =>
    induction r with
    | zero =>
      rw [Nat.card_eq_one_iff_unique.mpr ⟨ball_zero_radius _, hne _ _⟩]
      simp [ballFormula, Finset.sum_range_succ']
    | succ r ihr =>
      letI := ball_finite d r
      letI := ball_finite d (r+1)
      letI := ball_finite (d+1) r
      rw [← Nat.card_congr (Equiv.ofBijective _ (ballStep_bijective d r)),
        Nat.card_sum, Nat.card_sum, ih, ih, ihr, ballFormula_step]

/-- Exact cardinality of the ambient ball at every center. -/
theorem ambient_ball_card (hs : Function.Surjective φ) (h : NoShort φ r) (x : A) :
    Nat.card {y : A // wordDist φ hs x y ≤ r} =
      ∑ j ∈ Finset.range (min d r + 1), 2^j * d.choose j * r.choose j := by
  rw [← Nat.card_congr (localChart φ hs h x), ball_count, ballFormula]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : min d r + 1 ≤ d + 1)) ?_
  intro j hj hn
  simp only [Finset.mem_range] at hj hn
  rw [Nat.choose_eq_zero_of_lt (by omega : r < j)]
  simp

end
end TongWorld.LocalLatticeClock
