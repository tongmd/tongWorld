import TongWorld.MixedRaw
import TongWorld.MixedSwap
import TongWorld.TriBoth

/-! # Soundness of compact mixed triangular certificates

A successful scan gives visibility and the required weight at each
pivot and at every position strictly to its right in a different block.
The raw decoder works for any digit width.
-/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.Mixed

variable {w n l : ℕ} [NeZero n]

private def slices (w n : ℕ) [NeZero n] (u : ℕ) (i : Fin 3) : Fin n :=
  Fin.ofNat' _ (Packed.Wide.digit w u (2-i.val))

private def arms (w n l : ℕ) [NeZero n] (u : ℕ) : Arm n l := fun i =>
  let j := 4*(l-1-i.val)
  ((Fin.ofNat' _ (Packed.Wide.digit w u (j+3)), Fin.ofNat' _ (Packed.Wide.digit w u (j+2))),
   (Fin.ofNat' _ (Packed.Wide.digit w u (j+1)), Fin.ofNat' _ (Packed.Wide.digit w u j)))

private def code (x : Slot n) := n*x.1.val+x.2.val

private theorem align {x y : Slot n} (m : ℕ × ℕ × ℕ) (w s : ℕ) (hne : x.1 ≠ y.1) :
    mixedWeight (slices w n s) x y = idx w n s x.1.val y.1.val + x.2.val + y.2.val ∧
    ((mask m.1 m.2.1 m.2.2 x.1.val).testBit x.2.val = true ∨
      (mask m.1 m.2.1 m.2.2 (3-(x.1.val+y.1.val))).testBit
        (idx w n s x.1.val y.1.val) = true ∨
      (mask m.1 m.2.1 m.2.2 y.1.val).testBit y.2.val = true →
      MixedFits m (slices w n s) x y) := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  fin_cases a <;> fin_cases b <;> try exact (hne rfl).elim
  all_goals
    constructor
    · simp [mixedWeight,mixedCoord,slices,idx]
      ac_rfl
    · simp [MixedFits,mixedCoord,slices,idx,mask]
      tauto

private theorem beq (a b : ℕ) : Nat.beq a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem pivot_sound {x y : Slot n} {m : ℕ × ℕ × ℕ} {s : ℕ}
    (h : pivot w n m.1 m.2.1 m.2.2 s x.1.val x.2.val y.1.val y.2.val = true) :
    x.1 ≠ y.1 ∧ MixedFits m (slices w n s) x y ∧
    mixedWeight (slices w n s) x y + 1 = n := by
  simp only [pivot,beq,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    beq_eq_false_iff_ne,beq_iff_eq] at h
  have hn : x.1 ≠ y.1 := fun e => h.1.1 (congrArg Fin.val e)
  obtain ⟨hw,hf⟩ := align m w s hn
  exact ⟨hn,hf (or_assoc.mp h.2),(congrArg Nat.succ hw).trans h.1.2⟩

private theorem off_sound {x y : Slot n} {m : ℕ × ℕ × ℕ} {s v : ℕ}
    (h : off w n m.1 m.2.1 m.2.2 s v x.1.val x.2.val y.1.val = true)
    (hv : v.testBit (code y) = true) :
    x.1 = y.1 ∨ MixedFits m (slices w n s) x y ∧ n ≤ mixedWeight (slices w n s) x y := by
  let col := (v >>> (n*y.1.val)) % 2^n
  have hc : col.testBit y.2.val = true := by
    simpa only [col,code,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      y.2.isLt,decide_true,Bool.true_and] using hv
  by_cases he : x.1 = y.1
  · exact .inl he
  obtain ⟨hw,hf⟩ := align m w s he
  simp only [off,beq,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hz,hs⟩ := h.resolve_left (fun heq => he (Fin.ext heq))
  refine .inr ⟨hf ?_,?_⟩
  · rcases hs with (h|h)|h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      change col &&& _ = col at h
      simpa only [Nat.testBit_and,hc,Bool.true_and] using
        congrArg (fun u : ℕ => u.testBit y.2.val) h
  · change col &&& (2^(n-idx w n s x.1.val y.1.val-x.2.val)-1) = 0 at hz
    have hz' := congrArg (fun u : ℕ => u.testBit y.2.val) hz
    simp [hc] at hz'
    omega

private def Good (m : ℕ × ℕ × ℕ) (s : Fin 3 → Fin n) (d : Arm n l) (j : Fin l) : Prop :=
  ((d j).1.1 ≠ (d j).2.1 ∧ MixedFits m s (d j).1 (d j).2 ∧
    mixedWeight s (d j).1 (d j).2 + 1 = n) ∧
  ∀ k : Fin l, j < k → (d j).1.1 = (d k).2.1 ∨
    (MixedFits m s (d j).1 (d k).2 ∧ n ≤ mixedWeight s (d j).1 (d k).2)

private theorem walk_sound {m : ℕ × ℕ × ℕ} {s u : ℕ}
    (i : ℕ) (hi : i ≤ l) (v : ℕ)
    (hv : ∀ j : Fin l, i ≤ j.val → v.testBit (code (arms w n l u j).2) = true)
    (h : walk w n m.1 m.2.1 m.2.2 s u l i v = true) :
    ∀ j : Fin l, j.val < i → Good m (slices w n s) (arms w n l u) j := by
  let d := arms w n l u
  induction i generalizing v with
  | zero => intro j hj; omega
  | succ i ih =>
    rw [walk] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hd,h₀⟩,h₁⟩,h₂⟩,hr⟩ := h
    intro j hj
    by_cases he : j.val = i
    · have hj' : j = ⟨i,hi⟩ := Fin.ext he
      subst j
      constructor
      · exact pivot_sound hd
      · intro k hk
        apply off_sound _ (hv k hk)
        have hb : (d k).2.1 = 0 ∨ (d k).2.1 = 1 ∨ (d k).2.1 = 2 := by omega
        rcases hb with hb|hb|hb
        · rw [show (arms w n l u k).2.1 = 0 from hb]
          exact h₀
        · rw [show (arms w n l u k).2.1 = 1 from hb]
          exact h₁
        · rw [show (arms w n l u k).2.1 = 2 from hb]
          exact h₂
    · refine ih (Nat.le_of_succ_le hi) _ ?_ hr j (by omega)
      intro k hk
      change (v ||| 2^code (d ⟨i,hi⟩).2).testBit (code (d k).2) = true
      rw [Nat.testBit_or,Bool.or_eq_true]
      by_cases hki : k.val = i
      · have : k = ⟨i,hi⟩ := Fin.ext hki
        rw [this]
        exact .inr Nat.testBit_two_pow_self
      exact .inl (hv k (by omega))

theorem certified {r : ℕ} {records : List Record}
    (h : records.all (check w n r) = true)
    {m : ℕ × ℕ × ℕ} (hm : m ∈ records.map Prod.fst) : MixedCert n r m := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  have hc := List.all_eq_true.mp h v hv
  unfold check at hc
  have hs := walk_sound (m := v.1) _ le_rfl _ (by intro j hj; omega) hc
  exact ⟨_,_,fun j => (hs j j.isLt).1,fun j => (hs j j.isLt).2⟩

theorem certified32 {r : ℕ} {records : List Record}
    (h : records.all (check32 n r) = true)
    {m : ℕ × ℕ × ℕ} (hm : m ∈ records.map Prod.fst) : MixedCert n r m :=
  certified (w := 5) h hm

theorem certified_both {r : ℕ} {records : List Record}
    (h : records.all (check w n r) = true)
    {m : ℕ × ℕ × ℕ} (hm : m ∈ both records) : MixedCert n r m := by
  obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hm
  have hh : MixedCert n r v.1 := certified h (List.mem_map.mpr ⟨v,hv,rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact hh
  · exact hh.swap

theorem certified32_both {r : ℕ} {records : List Record}
    (h : records.all (check32 n r) = true)
    {m : ℕ × ℕ × ℕ} (hm : m ∈ both records) : MixedCert n r m :=
  certified_both (w := 5) h hm

end TongWorld.ArithmeticCuts.TriCut.HexCert.Mixed
