import TongWorld.PackedGroups

/-! # Rectangular coverage with separate first-mode labels

Only the second and third label sets have to agree. The first mode
can range over a larger set, as in the two low modes argument.
-/

namespace TongWorld.ArithmeticCuts.TriCut.Quick.Grouped
variable {L X : List ℕ} {t : Index} {x i : ℕ}

private theorem pair_bit {a : ℕ} {p : Pair L}
    (ok : source t (a,[p]) = true) (hx : x &&& a = a)
    (h : (p.2.1.row * (p.2.2.col % 2^L.length)).testBit i = true) :
    (rectCoverRow L L t.entries x).testBit i = true := by
  have ht := List.all_eq_true.mp ok p List.mem_cons_self
  let s := t.get (p.1/3)
  let u := orient (p.1%3) s
  have ha : a = u.1 ∧ p.2.1.mask = u.2.1 ∧ p.2.2.mask = u.2.2 := by
    simpa [and_assoc] using ht
  have hb : (RectRows.box L L x u.1 u.2.1 u.2.2).testBit i = true := by
    rw [← ha.1,← ha.2.1,← ha.2.2]
    change (Rows.box L x a p.2.1.mask p.2.2.mask).testBit i = true
    unfold Rows.box
    rw [if_pos hx,p.2.2.valid.1,stripe_factor,p.2.1.valid.2]
    exact h
  apply (bit_iff ..).mpr
  refine ⟨s,t.mem _,?_⟩
  simp only [area,Nat.testBit_or,Bool.or_eq_true]
  unfold u orient at hb
  split at hb
  · exact .inl (.inl hb)
  split at hb
  · exact .inr hb
  exact .inl (.inr hb)

private theorem group_bit {a : ℕ} {ps : List (Pair L)}
    (ok : source t (a,ps) = true) (hx : x &&& a = a)
    (h : (union ps).testBit i = true) :
    (rectCoverRow L L t.entries x).testBit i = true := by
  induction ps with
  | nil => simp [union] at h
  | cons p ps ih =>
    change (_ * _ ||| union ps).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    simp only [source,List.all_cons,Bool.and_eq_true] at ok
    rcases h with h|h
    · exact pair_bit (p:=p) (by simpa [source] using ok.1) hx h
    exact ih ok.2 h

private theorem full_bit {gs : List (Batch L)}
    (ok : gs.all (source t) = true) (h : (plane gs x).testBit i = true) :
    (rectCoverRow L L t.entries x).testBit i = true := by
  induction gs with
  | nil => simp [plane] at h
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    change (if Nat.beq (x &&& g.1) g.1 then union g.2 ||| plane gs x
      else plane gs x).testBit i = true at h
    split at h
    case isFalse => exact ih ok.2 h
    case isTrue ht =>
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      exact h.elim (fun hu => group_bit ok.1 (by simpa using ht) hu) (ih ok.2)

theorem covers_rect {gs : List (Batch L)}
    (ok : gs.all (source t) = true) (h : Checked gs X) :
    RectRowsCover X L L t.entries := by
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L.length*L.length
  · rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi]
    apply full_bit ok
    rw [h x hx,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  rw [Nat.testBit_two_pow_sub_one,decide_eq_false hi]
  exact Nat.testBit_eq_false_of_lt ((bound L L x t.entries).trans_le
    (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))

end TongWorld.ArithmeticCuts.TriCut.Quick.Grouped
