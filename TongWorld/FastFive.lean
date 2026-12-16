import TongWorld.FastHex
import TongWorld.FastFiveRaw

/-! # Soundness of the variable-width triangular minor validator

The bit scan is shared with the four-bit validator. Every width is
sound because the decoded slots are checked after reduction modulo
their respective sizes. A wider encoding only affects which witnesses
the input can express.
-/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.Packed

namespace Wide

private def slices (w n : ℕ) [NeZero n] (u : ℕ) (i : Fin 3) : Fin n :=
  Fin.ofNat' _ (digit w u (2-i.val))

private def arms (w n l : ℕ) [NeZero n] (u : ℕ) : Arm n l := fun i =>
  let j := 4*(l-1-i.val)
  ((Fin.ofNat' _ (digit w u (j+3)), Fin.ofNat' _ (digit w u (j+2))),
   (Fin.ofNat' _ (digit w u (j+1)), Fin.ofNat' _ (digit w u j)))

private theorem walk_eq (w n l : ℕ) [NeZero n] (m : ℕ × ℕ × ℕ) (s u : ℕ)
    (i : ℕ) (hi : i ≤ l) (v : ℕ) :
    scan m (slices w n s) (arms w n l u) i hi v = walk w n m.1 m.2.1 m.2.2 s u l i v := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [scan,walk,ih]
    have hb (a b : ℕ) : Nat.beq a b = (a == b) := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [off,pivot,hb]
    rfl

theorem certified {w n r : ℕ} [NeZero n] {records : List Record}
    (h : records.all (check w n r) = true)
    {m : ℕ × ℕ × ℕ} (hm : m ∈ records.map Prod.fst) : MinorCert n r m := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  have hc := List.all_eq_true.mp h v hv
  unfold check at hc
  rw [← walk_eq w n (r+r) v.1 v.2.1 v.2.2 _ le_rfl] at hc
  exact ⟨_,_,scan_chain hc⟩

end Wide

theorem certified32 {n r : ℕ} [NeZero n] {records : List Record}
    (h : records.all (check32 n r) = true)
    {m : ℕ × ℕ × ℕ} (hm : m ∈ records.map Prod.fst) : MinorCert n r m :=
  Wide.certified (w := 5) h hm

end TongWorld.ArithmeticCuts.TriCut.HexCert.Packed
