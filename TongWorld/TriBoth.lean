import TongWorld.TriHex
import TongWorld.TriRows

/-! # Transposes and concatenation of lists of triangular certificates -/

namespace TongWorld.ArithmeticCuts.TriCut

variable {n R : ℕ}

/-- Transpose a triangular minor and reverse both lists to restore
the triangular orientation. -/
theorem MinorCert.swap {a b c : ℕ} (h : MinorCert n R (a,b,c)) :
    MinorCert n R (a,c,b) := by
  obtain ⟨s,d,hdiag,htri⟩ := h
  have see (x y : Slot n) (hs : Sees s (a,b,c) x y) : Sees s (a,c,b) y x := by
    simp only [Sees,pick,add_comm y.1 x.1] at hs ⊢
    exact hs.imp id Or.symm
  have wt (x y : Slot n) : weight s y x = weight s x y := by
    simp only [weight,pick,add_comm y.1 x.1]
    omega
  refine ⟨s,fun i => (d i.rev).swap,?_,?_⟩
  · intro i
    obtain ⟨he,hs,hw⟩ := hdiag i.rev
    exact ⟨Ne.symm he,see _ _ hs,(congrArg Nat.succ (wt _ _)).trans hw⟩
  · intro i j hij
    rcases htri j.rev i.rev (Fin.rev_lt_rev.mpr hij) with he|⟨hs,hw⟩
    · exact .inl he.symm
    · exact .inr ⟨see _ _ hs,hw.trans_eq (wt _ _).symm⟩

namespace HexCert

variable [NeZero n] {u v : List Record}

/-- The reverse ordering in the last two modes is also available. -/
def both (rows : List Record) : List (ℕ × ℕ × ℕ) :=
  rows.flatMap fun d => [d.1,(d.1.1,d.1.2.2,d.1.2.1)]

theorem concat (hu : Valid n R u) (hv : Valid n R v) : Valid n R (u ++ v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

theorem certified_both (h : Valid n R u) {m : ℕ × ℕ × ℕ} (hm : m ∈ both u) :
    MinorCert n R m := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hm
  have hh : MinorCert n R d.1 := certified h (List.mem_map.mpr ⟨d,hd,rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact hh
  · exact hh.swap

end HexCert

end TongWorld.ArithmeticCuts.TriCut
