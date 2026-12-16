import TongWorld.TriMask

/-! # Checking triples of masks with a square bit array

Fix the first label and pack only the other two. Each plane can be
checked independently, keeping shifts below the square of the list length.
-/

namespace TongWorld.ArithmeticCuts.TriCut
namespace Rows

private def stripe (labels : List ℕ) (d a z : ℕ) :=
  labels.foldr (fun b v => (if b &&& a = a then z % 2^d else 0) ||| (v <<< d)) 0

private def box (labels : List ℕ) (x a b c : ℕ) :=
  if x &&& a = a then stripe labels labels.length b (stripe labels 1 c 1) else 0

end Rows

/-- Row x of the cover, with m² bits for all ordered choices of the
other two labels and all three rotations of each requirement. -/
def coverRow (labels : List ℕ) (bank : List (ℕ × ℕ × ℕ)) (x : ℕ) :=
  bank.foldr (fun s v =>
    Rows.box labels x s.1 s.2.1 s.2.2 |||
    Rows.box labels x s.2.2 s.1 s.2.1 ||| Rows.box labels x s.2.1 s.2.2 s.1 ||| v) 0

def RowsCover (labels : List ℕ) (bank : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ x ∈ labels, coverRow labels bank x = 2^(labels.length*labels.length)-1

namespace Rows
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

private theorem check_one {x y z j k a b c : ℕ}
    (hy : Tagged labels y j) (hz : Tagged labels z k) (hk : k < labels.length)
    (h : (box labels x a b c).testBit (j*labels.length+(k*1+0)) = true) :
    x &&& a = a ∧ y &&& b = b ∧ z &&& c = c := by
  unfold box at h
  split at h
  · obtain ⟨hb,h'⟩ := hy _ _ _ _ (by simpa using hk) h
    exact ⟨by assumption,hb,(hz _ _ _ _ (by decide) h').1⟩
  · simp at h

private theorem check_list {x y z j k : ℕ}
    (hy : Tagged labels y j) (hz : Tagged labels z k) (hk : k < labels.length)
    (L : List (ℕ × ℕ × ℕ))
    (h : (coverRow labels L x).testBit (j*labels.length+(k*1+0)) = true) :
    ∃ s ∈ L, Meets x y z s ∨ Meets y z x s ∨ Meets z x y s := by
  induction L with
  | nil => simp [coverRow] at h
  | cons s L ih =>
    change (_ ||| _ ||| _ ||| coverRow labels L x).testBit _ = true at h
    simp only [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h
    · exact ⟨s,List.mem_cons_self,.inl (check_one hy hz hk h)⟩
    · obtain ⟨a,b,c⟩ := check_one hy hz hk h
      exact ⟨s,List.mem_cons_self,.inr (.inl ⟨b,c,a⟩)⟩
    · obtain ⟨a,b,c⟩ := check_one hy hz hk h
      exact ⟨s,List.mem_cons_self,.inr (.inr ⟨c,a,b⟩)⟩
    · obtain ⟨a,b,c⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem _ b,c⟩

end Rows

open Rows
variable {n : ℕ} {labels : List ℕ}

private theorem row_down {X : Fin n → Prop} {x a : ℕ} (hx : Contains X x)
    (ha : x &&& a = a) : Contains X a := by
  intro i hi
  have h := congrArg (fun z : ℕ => z.testBit i.val) ha
  simp only [Nat.testBit_and,hi,Bool.and_true] at h
  exact hx i h

/-- The row tests certify one usable requirement in a cyclic ordering. -/
theorem row_dispatch {bank : List (ℕ × ℕ × ℕ)} (cover : RowsCover labels bank)
    {X Y Z : Fin n → Prop}
    (hX : ∃ x ∈ labels, Contains X x) (hY : ∃ y ∈ labels, Contains Y y)
    (hZ : ∃ z ∈ labels, Contains Z z) :
    ∃ s ∈ bank, Uses s X Y Z ∨ Uses s Y Z X ∨ Uses s Z X Y := by
  obtain ⟨x,hx,hx'⟩ := hX
  obtain ⟨y,hy,hy'⟩ := hY
  obtain ⟨z,hz,hz'⟩ := hZ
  obtain ⟨j,hj,h₂⟩ := tag hy
  obtain ⟨k,hk,h₃⟩ := tag hz
  have h : (coverRow labels bank x).testBit (j*labels.length+(k*1+0)) = true := by
    rw [cover x hx,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (packed_lt hj (by simpa using hk))
  obtain ⟨s,hs,h|h|h⟩ := check_list h₂ h₃ hk bank h
  · exact ⟨s,hs,.inl ⟨row_down hx' h.1,row_down hy' h.2.1,row_down hz' h.2.2⟩⟩
  · exact ⟨s,hs,.inr (.inl ⟨row_down hy' h.1,row_down hz' h.2.1,row_down hx' h.2.2⟩)⟩
  · exact ⟨s,hs,.inr (.inr ⟨row_down hz' h.1,row_down hx' h.2.1,row_down hy' h.2.2⟩)⟩

end TongWorld.ArithmeticCuts.TriCut
