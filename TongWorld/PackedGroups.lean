import TongWorld.QuickCodes
import TongWorld.QuickSubset

/-! # Grouping cyclic rectangles with a common first mask

A table entry can be used in any of three orientations. A group
stores pairs of factors together with indices into the original table.
The proof checks the indices separately from the unions of rectangles.
-/

namespace TongWorld.ArithmeticCuts.TriCut.Quick.Grouped

/-- A binary index uses the least significant bit first. -/
inductive Index where
  | leaf : Masks → Index
  | fork : Index → Index → Index

def Index.get : Index → ℕ → Masks
  | .leaf s, _ => s
  | .fork u v, i => if Nat.beq (Nat.mod i 2) 0 then u.get (i/2) else v.get (i/2)

def Index.entries : Index → List Masks
  | .leaf s => [s]
  | .fork u v => u.entries ++ v.entries

theorem Index.mem (t : Index) (j : ℕ) : t.get j ∈ t.entries := by
  induction t generalizing j with
  | leaf => simp [get,entries]
  | fork u v hu hv =>
    rw [get,entries,List.mem_append]
    split
    · exact .inl (hu _)
    · exact .inr (hv _)

variable {L : List ℕ}
abbrev Pair (L : List ℕ) := ℕ × Factor L × Factor L
abbrev Batch (L : List ℕ) := ℕ × List (Pair L)

def orient (i : ℕ) (s : Masks) :=
  if Nat.beq i 0 then s else if Nat.beq i 1 then (s.2.1,s.2.2,s.1) else (s.2.2,s.1,s.2.1)

def source (t : Index) (g : Batch L) : Bool :=
  g.2.all fun p =>
    let s := orient (Nat.mod p.1 3) (t.get (Nat.div p.1 3))
    Nat.beq g.1 s.1 && Nat.beq p.2.1.mask s.2.1 && Nat.beq p.2.2.mask s.2.2

def union (ps : List (Pair L)) : ℕ :=
  ps.foldr (fun p z => Nat.lor (Nat.mul p.2.1.row (Nat.mod p.2.2.col (Nat.pow 2 L.length))) z) 0

def plane (gs : List (Batch L)) (x : ℕ) : ℕ :=
  gs.foldr (fun g z =>
    if Nat.beq (Nat.land x g.1) g.1 then Nat.lor (union g.2) z else z) 0

private theorem pair_ok {ps : List (Pair L)} {i : ℕ}
    (h : (union ps).testBit i = true) :
    ∃ p ∈ ps, (p.2.1.row * (p.2.2.col % 2^L.length)).testBit i = true := by
  induction ps with
  | nil => simp [union] at h
  | cons p ps ih =>
    change (_ * _ ||| union ps).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨p,List.mem_cons_self,h⟩
    obtain ⟨p',hp,h'⟩ := ih h
    exact ⟨p',List.mem_cons_of_mem _ hp,h'⟩

private theorem in_plane {gs : List (Batch L)} {x i : ℕ}
    (h : (plane gs x).testBit i = true) :
    ∃ g ∈ gs, x &&& g.1 = g.1 ∧ (union g.2).testBit i = true := by
  induction gs with
  | nil => simp [plane] at h
  | cons g gs ih =>
    have aux : (plane gs x).testBit i = true →
        ∃ v ∈ g :: gs, x &&& v.1 = v.1 ∧ (union v.2).testBit i = true := by
      intro hx
      obtain ⟨v,hv,he,h'⟩ := ih hx
      exact ⟨v,List.mem_cons_of_mem _ hv,he,h'⟩
    change (if Nat.beq (x &&& g.1) g.1 then union g.2 ||| plane gs x
      else plane gs x).testBit i = true at h
    split at h
    case isFalse => exact aux h
    case isTrue ht =>
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      exact h.elim (fun hg => ⟨g,List.mem_cons_self,by simpa using ht,hg⟩) aux

private theorem bind_bit {g : Batch L} {t : Index} {i x : ℕ}
    (ok : source t g = true) (hx : x &&& g.1 = g.1) (h : (union g.2).testBit i = true) :
    (rectCoverRow L L t.entries x).testBit i = true := by
  obtain ⟨p,hp,he⟩ := pair_ok h
  have ht := List.all_eq_true.mp ok p hp
  let s := t.get (p.1/3)
  let a := orient (p.1%3) s
  have ha : g.1 = a.1 ∧ p.2.1.mask = a.2.1 ∧ p.2.2.mask = a.2.2 := by
    simpa [and_assoc] using ht
  have hb : (RectRows.box L L x a.1 a.2.1 a.2.2).testBit i = true := by
    rw [← ha.1,← ha.2.1,← ha.2.2]
    change (Rows.box L x g.1 p.2.1.mask p.2.2.mask).testBit i = true
    unfold Rows.box
    rw [if_pos hx,p.2.2.valid.1,stripe_factor,p.2.1.valid.2]
    exact he
  apply (bit_iff ..).mpr
  refine ⟨s,t.mem _,?_⟩
  simp only [area,Nat.testBit_or,Bool.or_eq_true]
  unfold a orient at hb
  split at hb
  · exact .inl (.inl hb)
  split at hb
  · exact .inr hb
  exact .inl (.inr hb)

theorem covers {t : Index} {gs : List (Batch L)}
    (ok : gs.all (source t) = true)
    (h : ∀ x ∈ L, plane gs x = 2^(L.length*L.length)-1) :
    RowsCover L t.entries := by
  intro x hx
  change rectCoverRow L L t.entries x = _
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L.length*L.length
  · have hb : (plane gs x).testBit i = true := by
      rw [h x hx,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
    obtain ⟨g,hg,he,h'⟩ := in_plane hb
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi]
    exact bind_bit (List.all_eq_true.mp ok g hg) he h'
  rw [Nat.testBit_two_pow_sub_one,decide_eq_false hi]
  exact Nat.testBit_eq_false_of_lt ((bound L L x t.entries).trans_le
    (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))

def Checked (gs : List (Batch L)) (xs : List ℕ) :=
  ∀ x ∈ xs, plane gs x = 2^(L.length*L.length)-1

theorem merge {gs : List (Batch L)} {xs ys : List ℕ}
    (h : Checked gs xs) (k : Checked gs ys) : Checked gs (xs ++ ys) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (k x)

theorem finish_check {gs : List (Batch L)} {xs : List ℕ}
    (h : Checked gs xs) (he : xs = L) : ∀ x ∈ L, plane gs x = 2^(L.length*L.length)-1 :=
  fun x hx => h x (he.symm ▸ hx)

end TongWorld.ArithmeticCuts.TriCut.Quick.Grouped
