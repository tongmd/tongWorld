import TongWorld.RobustMerge

/-! # Cyclic addition as an exact endpoint decoder

Translations of the cycle act on records in Fin N. Starting at zero identifies
each translation with its endpoint. The last lemma tests the graph of the
decoder by reduction of a nonnegative integer modulo N.
-/

namespace TongWorld.ArithmeticCuts

/-- Addition of two endpoint records on the cycle. -/
def cyclicDecoder {N : ℕ} (i j : Fin N) : Fin N := i + j

/-- Every record is the endpoint of a translation from zero. -/
theorem cyclicDecoder_reach (N : ℕ) [NeZero N] :
    Function.Surjective (fun g : Multiplicative (Fin N) => g • (0 : Fin N)) := by
  intro i
  exact ⟨Multiplicative.ofAdd i, show i + 0 = i from add_zero i⟩

/-- The same decoder recovers the endpoint in both orders. -/
theorem cyclicDecoder_exact (N : ℕ) [NeZero N] :
    RecordMerge.Exact (Multiplicative (Fin N)) (0 : Fin N) cyclicDecoder := by
  intro g h
  change (g.toAdd + 0) + (h.toAdd + 0) = (g.toAdd + h.toAdd) + 0 ∧
    (g.toAdd + 0) + (h.toAdd + 0) = (h.toAdd + g.toAdd) + 0
  simp [add_comm]

/-- Every coordinate slice of the graph is a permutation matrix. -/
theorem cyclicDecoder_latin (N : ℕ) [NeZero N] :
    Latin (fun i j k : Fin N => cyclicDecoder i j = k) :=
  exact_latin 0 (cyclicDecoder_reach N) (cyclicDecoder_exact N)

/-- Adding a full period before subtraction avoids truncation at zero. -/
theorem cyclicDecoder_eq_iff {N : ℕ} [NeZero N] (i j k : Fin N) :
    cyclicDecoder i j = k ↔ (i.val + j.val + N - k.val) % N = 0 := by
  rw [cyclicDecoder, ← sub_eq_zero, sub_eq_add_neg, Fin.ext_iff]
  simp only [Fin.val_add, Fin.coe_neg, Fin.val_zero, Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.add_sub_assoc k.isLt.le]

end TongWorld.ArithmeticCuts
