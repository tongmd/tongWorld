import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise

/-! # Checking all triples of masks by one binary expansion

Each coordinate ranges over the same list of masks. Three nested blocks
of widths 1, m and m² record all m³ choices, including repeated masks.
A set bit witnesses an entry of the bank in some cyclic ordering.
-/

namespace TongWorld.ArithmeticCuts.TriCut

private def pack (d : ℕ) (f : ℕ → ℕ) (xs : List ℕ) :=
  xs.foldr (fun a b => (f a % 2^d) ||| (b <<< d)) 0

private def grow (labels : List ℕ) (d a z : ℕ) :=
  pack d (fun b => if b &&& a = a then z else 0) labels

private def box (labels : List ℕ) (a b c : ℕ) : ℕ :=
  grow labels (labels.length * labels.length) a (grow labels labels.length b (grow labels 1 c 1))

/-- Bitwise union of the boxes corresponding to all cyclic rotations. -/
def coverBits (labels : List ℕ) (lst : List (ℕ × ℕ × ℕ)) :=
  lst.foldr (fun s w =>
    box labels s.1 s.2.1 s.2.2 |||
      box labels s.2.2 s.1 s.2.1 ||| box labels s.2.1 s.2.2 s.1 ||| w) 0

private theorem pack_index {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    ∃ i < xs.length, ∀ d k (f : ℕ → ℕ), k < d →
      (pack d f xs).testBit (i*d+k) = (f x).testBit k := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · refine ⟨0,by simp,fun d k f hk => ?_⟩
      simp [pack, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,hk,not_le_of_lt hk]
    · obtain ⟨i,hi,h⟩ := ih hx
      refine ⟨i+1,by simpa,fun d k f hk => ?_⟩
      change ((f a % 2^d) ||| (pack d f xs <<< d)).testBit ((i+1)*d+k) = _
      rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.add_mul,one_mul]
      simp [show ¬ i*d+d+k < d by omega, show i*d+d+k ≥ d by omega,
        show i*d+d+k-d = i*d+k by omega, h d k f hk]

private theorem packed_lt {i m d k : ℕ} (hi : i < m) (hk : k < d) :
    i*d+k < m*d := by
  exact (Nat.add_lt_add_left hk _).trans_le
    (by simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right d (show i+1 ≤ m from hi))

private def Tagged (labels : List ℕ) (x i : ℕ) : Prop :=
  ∀ d a z k, k < d → (grow labels d a z).testBit (i*d+k) = true →
    x &&& a = a ∧ z.testBit k = true

variable {labels : List ℕ}

private theorem tag {x : ℕ} (hx : x ∈ labels) : ∃ i < labels.length, Tagged labels x i := by
  obtain ⟨i,hi,h⟩ := pack_index hx
  refine ⟨i,hi,fun d a z k hk hg => ?_⟩
  unfold grow at hg
  rw [h _ _ _ hk] at hg
  split at hg
  · exact ⟨by assumption,hg⟩
  · simp at hg

private def Meets (x y z : ℕ) (s : ℕ × ℕ × ℕ) : Prop :=
  x &&& s.1 = s.1 ∧ y &&& s.2.1 = s.2.1 ∧ z &&& s.2.2 = s.2.2

private theorem check_one {x y z i j k a b c : ℕ}
    (hx : Tagged labels x i) (hy : Tagged labels y j) (hz : Tagged labels z k)
    (hj : j < labels.length) (hk : k < labels.length)
    (h : (box labels a b c).testBit
        (i*(labels.length*labels.length)+(j*labels.length+(k*1+0))) = true) :
    x &&& a = a ∧ y &&& b = b ∧ z &&& c = c := by
  unfold box at h
  obtain ⟨ha,h'⟩ := hx _ _ _ _ (packed_lt hj (by simpa using hk)) h
  obtain ⟨hb,h''⟩ := hy _ _ _ _ (by simpa using hk) h'
  exact ⟨ha,hb,(hz _ _ _ _ (by decide) h'').1⟩

private theorem check_list {x y z i j k : ℕ}
    (hx : Tagged labels x i) (hy : Tagged labels y j) (hz : Tagged labels z k)
    (hj : j < labels.length) (hk : k < labels.length)
    (L : List (ℕ × ℕ × ℕ))
    (h : (coverBits labels L).testBit
        (i*(labels.length*labels.length)+(j*labels.length+(k*1+0))) = true) :
    ∃ s ∈ L, Meets x y z s ∨ Meets y z x s ∨ Meets z x y s := by
  induction L with
  | nil => simp [coverBits] at h
  | cons s L ih =>
    change (_ ||| _ ||| _ ||| coverBits labels L).testBit _ = true at h
    simp only [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h
    · exact ⟨s,List.mem_cons_self,.inl (check_one hx hy hz hj hk h)⟩
    · obtain ⟨a,b,c⟩ := check_one hx hy hz hj hk h
      exact ⟨s,List.mem_cons_self,.inr (.inl ⟨b,c,a⟩)⟩
    · obtain ⟨a,b,c⟩ := check_one hx hy hz hj hk h
      exact ⟨s,List.mem_cons_self,.inr (.inr ⟨c,a,b⟩)⟩
    · obtain ⟨a,b,c⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem _ b,c⟩

variable {n : ℕ}

/-- Every position selected by the mask belongs to X. -/
def Contains (X : Fin n → Prop) (x : ℕ) : Prop :=
  ∀ i : Fin n, x.testBit i.val = true → X i

/-- The three masks may be used in the respective position sets. -/
def Uses (s : ℕ × ℕ × ℕ) (X Y Z : Fin n → Prop) : Prop :=
  Contains X s.1 ∧ Contains Y s.2.1 ∧ Contains Z s.2.2

private theorem down {X : Fin n → Prop} {x a : ℕ} (hx : Contains X x)
    (ha : x &&& a = a) : Contains X a := by
  intro i hi
  have h := congrArg (fun z : ℕ => z.testBit i.val) ha
  simp only [Nat.testBit_and,hi,Bool.and_true] at h
  exact hx i h

/-- An all-ones certificate suffices for any three position sets containing
a label. The number of positions need not equal the length of the list. -/
theorem mask_dispatch {bank : List (ℕ × ℕ × ℕ)}
    (cover : coverBits labels bank = 2^(labels.length*(labels.length*labels.length))-1)
    {X Y Z : Fin n → Prop}
    (hX : ∃ x ∈ labels, Contains X x) (hY : ∃ y ∈ labels, Contains Y y)
    (hZ : ∃ z ∈ labels, Contains Z z) :
    ∃ s ∈ bank, Uses s X Y Z ∨ Uses s Y Z X ∨ Uses s Z X Y := by
  obtain ⟨x,hx,hx'⟩ := hX
  obtain ⟨y,hy,hy'⟩ := hY
  obtain ⟨z,hz,hz'⟩ := hZ
  obtain ⟨i,hi,h₁⟩ := tag hx
  obtain ⟨j,hj,h₂⟩ := tag hy
  obtain ⟨k,hk,h₃⟩ := tag hz
  have h : (coverBits labels bank).testBit
        (i*(labels.length*labels.length)+(j*labels.length+(k*1+0))) = true := by
    rw [cover,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (packed_lt hi (packed_lt hj (by simpa using hk)))
  obtain ⟨s,hs,h|h|h⟩ := check_list h₁ h₂ h₃ hj hk bank h
  · exact ⟨s,hs,.inl ⟨down hx' h.1,down hy' h.2.1,down hz' h.2.2⟩⟩
  · exact ⟨s,hs,.inr (.inl ⟨down hy' h.1,down hz' h.2.1,down hx' h.2.2⟩)⟩
  · exact ⟨s,hs,.inr (.inr ⟨down hz' h.1,down hx' h.2.1,down hy' h.2.2⟩)⟩

end TongWorld.ArithmeticCuts.TriCut
