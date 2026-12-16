import TongWorld.DuoOption
import TongWorld.DuoBits

/-! # From the bit calculation to a pair of shifts

A target window starts at offset l. Every marked position is an actual pivot.
Propagation follows both directions of each edge. The first m positions
beyond the window serve as zero boundary values in the truncated algebra.
-/

namespace TongWorld.ArithmeticCuts.Pencil.Duo
variable {m n l y z a b d c u v e r : ℕ} {Y : Fin n → Prop}

def Marks (Y : Fin n → Prop) (l y : ℕ) : Prop :=
  ∀ j : Fin n, ∀ i, j.val = l+i → y.testBit i = true → Y j

private theorem filled (h : fills m c z = true) {j : ℕ} (lo : c ≤ j) (hi : j < m) :
    z.testBit j = true := by
  have he := congrArg (fun x : ℕ => x.testBit j) (beq_iff_eq.mp h)
  simpa [Nat.testBit_mod_two_pow,hi,not_lt.mpr lo] using he

theorem single_ok (hn : n = l+m) (hu : v ≤ u) (hy : Marks Y l y)
    (h : fills m (m-u) (y ||| (y <<< a)) = true) (hm : u ≤ m) : SafeShift Y v a := by
  intro j hj hne
  have he := filled h (j:=j.val-l) (by omega) (by omega)
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with h|⟨hl,h⟩
  · exact (hne (hy j _ (by omega) h)).elim
  · exact ⟨⟨j.val-a,by omega⟩,hy _ _ (by simp; omega) h,by simp; omega⟩

private theorem flood_ok (J : ℕ → Prop)
    (he : ∀ i, e.testBit i = true → (J i ↔ J (i+d)))
    (hz : ∀ i, z.testBit i = true → ¬ J i) :
    ∀ i, (flood e d z r).testBit i = true → ¬ J i := by
  induction r generalizing z with
  | zero => exact hz
  | succ r ih =>
    rw [flood]
    apply ih
    intro i h hi
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ((h|⟨ha,hb⟩)|⟨hc,ha,hb⟩)
    · exact hz _ h hi
    · exact hz _ hb (by rw [Nat.add_comm]; exact (he _ ha).mp hi)
    · exact hz _ hb ((he _ ha).mpr (by rwa [Nat.sub_add_cancel hc]))

theorem pair_ok (hn : n = l+m) (hu : v ≤ u) (hy : Marks Y l y)
    (hm : u ≤ m) (hab : a < b) (h : paired m u y a b c r = true) :
    SafePair Y v a b := by
  simp only [paired,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hcu,hf⟩ := h
  refine ⟨l+c,by omega,?_⟩
  intro J hr ha he j hj
  have hrj := hr _ hj
  let H := fun i => J (l+i)
  have hd : ∀ i, ((y <<< a) &&& ((2^(m-c)-1) <<< c)).testBit i = true →
      (H i ↔ H (i+(b-a))) := by
    intro i hi
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨⟨hia,hp⟩,hic,hlt⟩ := hi
    let k : Fin n := ⟨l+(i-a),by omega⟩
    have hk : k.val = l+(i-a) := rfl
    have ht := he k (hy k _ hk hp) (by omega) (by omega)
    unfold H
    rwa [show l+i=k.val+a by omega,show l+(i+(b-a))=k.val+b by omega]
  have hz : ∀ i, (y ||| ((2^m-1) <<< m)).testBit i = true → ¬ H i := by
    intro i hi hh
    have ht := hr _ hh
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at hi
    rcases hi with h|⟨h,_⟩
    · exact ha ⟨l+i,by omega⟩ (hy _ _ rfl h) hh
    · omega
  exact flood_ok H hd hz (j-l) (filled hf (by omega) (by omega))
    (by unfold H; rwa [Nat.add_sub_of_le (by omega : l ≤ j)])

end TongWorld.ArithmeticCuts.Pencil.Duo
