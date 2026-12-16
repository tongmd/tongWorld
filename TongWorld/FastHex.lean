import TongWorld.TriHex
import TongWorld.FastHexRaw

/-! # Checking a triangular minor one block at a time

Read the diagonal from the last pivot to the first. The set of columns
already visited occupies three consecutive blocks of n bits. A mask
comparison per block checks every entry to the right of a pivot.
-/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert

namespace Packed

variable {n l : ℕ}

private def code (x : Slot n) := n*x.1.val+x.2.val

private def zeros (m : ℕ × ℕ × ℕ) (s : Fin 3 → Fin n)
    (x : Slot n) (v : ℕ) (b : Fin 3) : Bool :=
  x.1.val == b.val ||
    let w := (v >>> (n*b.val)) % 2^n
    let k := (pick s x.1 b).val
    w &&& (2^(n-k-x.2.val)-1) == 0 &&
      (m.1.testBit k || m.2.1.testBit x.2.val || (w &&& m.2.2 == w))

private def diag (m : ℕ × ℕ × ℕ) (s : Fin 3 → Fin n) (x y : Slot n) : Bool :=
  x.1.val != y.1.val && weight s x y + 1 == n &&
    (m.1.testBit (pick s x.1 y.1).val || m.2.1.testBit x.2.val || m.2.2.testBit y.2.val)

def scan (m : ℕ × ℕ × ℕ) (s : Fin 3 → Fin n) (d : Arm n l) :
    (i : ℕ) → i ≤ l → ℕ → Bool
  | 0, _, _ => true
  | i+1, h, v =>
    let a := d ⟨i,h⟩
    diag m s a.1 a.2 && zeros m s a.1 v 0 && zeros m s a.1 v 1 &&
    zeros m s a.1 v 2 && scan m s d i (Nat.le_of_succ_le h) (v ||| 2^code a.2)

private theorem zeros_sound {m : ℕ × ℕ × ℕ} {s : Fin 3 → Fin n}
    {x y : Slot n} {v : ℕ} (h : zeros m s x v y.1 = true)
    (hv : v.testBit (code y) = true) :
    x.1 = y.1 ∨ Sees s m x y ∧ n ≤ weight s x y := by
  let w := (v >>> (n*y.1.val)) % 2^n
  have hw : w.testBit y.2.val = true := by
    simpa only [w,code,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      y.2.isLt,decide_true,Bool.true_and] using hv
  simp only [zeros,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with h|⟨hz,hs⟩
  · exact .inl (Fin.ext h)
  refine .inr ⟨?_,?_⟩
  · rcases hs with (h|h)|h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      change w &&& m.2.2 = w at h
      simpa only [Nat.testBit_and,hw,Bool.true_and] using
        congrArg (fun u : ℕ => u.testBit y.2.val) h
  · change w &&& _ = 0 at hz
    have he := congrArg (fun u : ℕ => u.testBit y.2.val) hz
    simp [hw] at he
    unfold weight
    omega

private theorem scan_sound {m : ℕ × ℕ × ℕ} {s : Fin 3 → Fin n} {d : Arm n l}
    (i : ℕ) (hi : i ≤ l) (v : ℕ)
    (hv : ∀ j : Fin l, i ≤ j.val → v.testBit (code (d j).2) = true)
    (h : scan m s d i hi v = true) :
    ∀ j : Fin l, j.val < i →
      ((d j).1.1 ≠ (d j).2.1 ∧ Sees s m (d j).1 (d j).2 ∧
        weight s (d j).1 (d j).2 + 1 = n) ∧
      ∀ k : Fin l, j < k → (d j).1.1 = (d k).2.1 ∨
        (Sees s m (d j).1 (d k).2 ∧ n ≤ weight s (d j).1 (d k).2) := by
  induction i generalizing v with
  | zero => intro j hj; omega
  | succ i ih =>
    simp only [scan,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hd,h₀⟩,h₁⟩,h₂⟩,hr⟩ := h
    intro j hj
    by_cases he : j.val = i
    · have hj' : j = ⟨i,hi⟩ := Fin.ext he
      subst j
      constructor
      · simp only [diag,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at hd
        exact ⟨fun e => hd.1.1 (congrArg Fin.val e),or_assoc.mp hd.2,hd.1.2⟩
      · intro k hk
        apply zeros_sound _ (hv k hk)
        have ht : k.val < l := k.isLt
        have hb : (d k).2.1 = 0 ∨ (d k).2.1 = 1 ∨ (d k).2.1 = 2 := by omega
        rcases hb with hb|hb|hb
        · rwa [hb]
        · rwa [hb]
        · rwa [hb]
    · refine ih _ _ ?_ hr j (by omega)
      intro k hk
      rw [Nat.testBit_or,Bool.or_eq_true]
      by_cases hki : k.val = i
      · have : k = ⟨i,hi⟩ := Fin.ext hki
        rw [this]
        exact .inr Nat.testBit_two_pow_self
      exact .inl (hv k (by omega))

/-- Soundness of the bit scan is independent of the encoding of indices. -/
theorem scan_chain {m : ℕ × ℕ × ℕ} {s : Fin 3 → Fin n} {d : Arm n l}
    (hc : scan m s d l le_rfl 0 = true) : Chain m s d := by
  have hs := scan_sound _ _ _ (by intro j hj; omega) hc
  exact ⟨fun j => (hs j j.isLt).1,fun j => (hs j j.isLt).2⟩

private def sliceList (n : ℕ) [NeZero n] (u : ℕ) (i : Fin 3) : Fin n :=
  Fin.ofNat' _ (nibble u (2-i.val))

private def arms (n l : ℕ) [NeZero n] (u : ℕ) : Arm n l := fun i =>
  let j := 4*(l-1-i.val)
  ((Fin.ofNat' _ (nibble u (j+3)), Fin.ofNat' _ (nibble u (j+2))),
   (Fin.ofNat' _ (nibble u (j+1)), Fin.ofNat' _ (nibble u j)))

private theorem walk_eq (n l : ℕ) [NeZero n] (m : ℕ × ℕ × ℕ) (s u : ℕ)
    (i : ℕ) (hi : i ≤ l) (v : ℕ) :
    scan m (sliceList n s) (arms n l u) i hi v = walk n m.1 m.2.1 m.2.2 s u l i v := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [scan,walk]
    rw [ih]
    have hb (a b : ℕ) : Nat.beq a b = (a == b) := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [off,pivot,hb]
    rfl

theorem valid {n r : ℕ} [NeZero n] {records : List Record}
    (h : records.all (check n r) = true) : Valid n r records := by
  intro v hv
  have hc := List.all_eq_true.mp h v hv
  unfold check at hc
  rw [← walk_eq n (r+r) v.1 v.2.1 v.2.2 _ le_rfl] at hc
  exact scan_chain hc

end Packed

end TongWorld.ArithmeticCuts.TriCut.HexCert
