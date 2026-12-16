import TongWorld.TriMask

/-! # Checking a rectangular product of three lists of masks -/

namespace TongWorld.ArithmeticCuts.TriCut
namespace RectRows

def stripe (labels : List ℕ) (d a z : ℕ) :=
  labels.foldr (fun b v => (if b &&& a = a then z % 2^d else 0) ||| (v <<< d)) 0

def box (ly lz : List ℕ) (x a b c : ℕ) :=
  if x &&& a = a then stripe ly lz.length b (stripe lz 1 c 1) else 0

end RectRows

/-- A separate list for each of the two remaining coordinates
allows different requirements on the middle and last pivots. -/
def rectCoverRow (ly lz : List ℕ) (bank : List (ℕ × ℕ × ℕ)) (x : ℕ) :=
  bank.foldr (fun s v =>
    RectRows.box ly lz x s.1 s.2.1 s.2.2 |||
    RectRows.box ly lz x s.2.2 s.1 s.2.1 ||| RectRows.box ly lz x s.2.1 s.2.2 s.1 ||| v) 0

def RectRowsCover (lx ly lz : List ℕ) (bank : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ x ∈ lx, rectCoverRow ly lz bank x = 2^(ly.length*lz.length)-1

namespace RectRows
variable {labels : List ℕ}

private def Tagged (labels : List ℕ) (x i : ℕ) : Prop :=
  ∀ d a z k, k < d → (stripe labels d a z).testBit (i*d+k) = true →
    x &&& a = a ∧ z.testBit k = true

private theorem tag {x : ℕ} (hx : x ∈ labels) : ∃ i < labels.length, Tagged labels x i := by
  induction labels with
  | nil => simp at hx
  | cons b L ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · refine ⟨0,by simp,fun d a z k hk h => ?_⟩
      by_cases he : x &&& a = a
      · exact ⟨he,by simpa [stripe,he,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
          hk,not_le_of_lt hk] using h⟩
      · simp [stripe,he,Nat.testBit_shiftLeft,not_le_of_lt hk] at h
    · obtain ⟨i,hi,ht⟩ := ih hx
      refine ⟨i+1,by simpa,fun d a z k hk h => ht d a z k hk ?_⟩
      change ((if b &&& a = a then z % 2^d else 0) |||
        (stripe L d a z <<< d)).testBit ((i+1)*d+k) = true at h
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.add_mul,one_mul] at h
      split at h <;> simpa [Nat.testBit_mod_two_pow,show ¬ i*d+d+k < d by omega,
        show i*d+d+k ≥ d by omega,show i*d+d+k-d = i*d+k by omega] using h

private theorem packed_lt {i m d k : ℕ} (hi : i < m) (hk : k < d) :
    i*d+k < m*d := by
  exact (Nat.add_lt_add_left hk _).trans_le
    (by simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right d (show i+1 ≤ m from hi))

private def Meets (x y z : ℕ) (s : ℕ × ℕ × ℕ) : Prop :=
  x &&& s.1 = s.1 ∧ y &&& s.2.1 = s.2.1 ∧ z &&& s.2.2 = s.2.2

variable {ly lz : List ℕ}

private theorem check_one {x y z j k a b c : ℕ}
    (hy : Tagged ly y j) (hz : Tagged lz z k) (hk : k < lz.length)
    (h : (box ly lz x a b c).testBit (j*lz.length+(k*1+0)) = true) :
    x &&& a = a ∧ y &&& b = b ∧ z &&& c = c := by
  unfold box at h
  split at h
  · obtain ⟨hb,h'⟩ := hy _ _ _ _ (by simpa using hk) h
    exact ⟨by assumption,hb,(hz _ _ _ _ (by decide) h').1⟩
  · simp at h

private theorem check_list {x y z j k : ℕ}
    (hy : Tagged ly y j) (hz : Tagged lz z k) (hk : k < lz.length)
    (L : List (ℕ × ℕ × ℕ))
    (h : (rectCoverRow ly lz L x).testBit (j*lz.length+(k*1+0)) = true) :
    ∃ s ∈ L, Meets x y z s ∨ Meets y z x s ∨ Meets z x y s := by
  induction L with
  | nil => simp [rectCoverRow] at h
  | cons s L ih =>
    change (_ ||| _ ||| _ ||| rectCoverRow ly lz L x).testBit _ = true at h
    simp only [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h
    · exact ⟨s,List.mem_cons_self,.inl (check_one hy hz hk h)⟩
    · obtain ⟨a,b,c⟩ := check_one hy hz hk h
      exact ⟨s,List.mem_cons_self,.inr (.inl ⟨b,c,a⟩)⟩
    · obtain ⟨a,b,c⟩ := check_one hy hz hk h
      exact ⟨s,List.mem_cons_self,.inr (.inr ⟨c,a,b⟩)⟩
    · obtain ⟨a,b,c⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem _ b,c⟩

end RectRows

open RectRows
variable {n : ℕ} {lx ly lz : List ℕ}

private theorem rect_down {X : Fin n → Prop} {x a : ℕ} (hx : Contains X x)
    (ha : x &&& a = a) : Contains X a := by
  intro i hi
  have h := congrArg (fun z : ℕ => z.testBit i.val) ha
  simp only [Nat.testBit_and,hi,Bool.and_true] at h
  exact hx i h

/-- The row tests certify one usable requirement in a cyclic ordering. -/
theorem rect_row_dispatch {bank : List (ℕ × ℕ × ℕ)} (cover : RectRowsCover lx ly lz bank)
    {X Y Z : Fin n → Prop}
    (hX : ∃ x ∈ lx, Contains X x) (hY : ∃ y ∈ ly, Contains Y y)
    (hZ : ∃ z ∈ lz, Contains Z z) :
    ∃ s ∈ bank, Uses s X Y Z ∨ Uses s Y Z X ∨ Uses s Z X Y := by
  obtain ⟨x,hx,hx'⟩ := hX
  obtain ⟨y,hy,hy'⟩ := hY
  obtain ⟨z,hz,hz'⟩ := hZ
  obtain ⟨j,hj,h₂⟩ := tag hy
  obtain ⟨k,hk,h₃⟩ := tag hz
  have h : (rectCoverRow ly lz bank x).testBit (j*lz.length+(k*1+0)) = true := by
    rw [cover x hx,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (packed_lt hj (by simpa using hk))
  obtain ⟨s,hs,h|h|h⟩ := check_list h₂ h₃ hk bank h
  · exact ⟨s,hs,.inl ⟨rect_down hx' h.1,rect_down hy' h.2.1,rect_down hz' h.2.2⟩⟩
  · exact ⟨s,hs,.inr (.inl ⟨rect_down hy' h.1,rect_down hz' h.2.1,rect_down hx' h.2.2⟩)⟩
  · exact ⟨s,hs,.inr (.inr ⟨rect_down hz' h.1,rect_down hx' h.2.1,rect_down hy' h.2.2⟩)⟩

end TongWorld.ArithmeticCuts.TriCut
