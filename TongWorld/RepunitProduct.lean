import TongWorld.RepunitEnergy
import Mathlib.Data.Fin.Rev

/-! # A cyclic product with repunit denominator -/

namespace TongWorld.ArithmeticCuts

/-- The reversed output digit shifts the decoder to the highest power.
For each input pair the other digits exhaust the remaining exponents. -/
theorem repunit_product {N m B : ℕ} {ε : ℝ} (hN : 0 < N) (hB : 2 ≤ B)
    (hmB : B ≡ 1 [MOD m]) (hε : 2/(B:ℝ)^2 ≤ ε^2) :
    CyclicFeasible N m (cyclicRepunit N B) ε := by
  letI : NeZero N := ⟨hN.ne'⟩
  let perm (i j : Fin N) := Fin.revPerm.trans (Equiv.addLeft (cyclicDecoder i j))
  have hval (i j k : Fin N) : (perm i j k).val = (i.val+j.val+k.rev.val)%N := by
    change (i + j + k.rev).val = _
    rw [Fin.val_add, Fin.val_add, Nat.mod_add_mod]
  have hdecode (i j k : Fin N) : cyclicDecoder i j = k ↔ (perm i j k).val = N-1 := by
    have htop : (perm i j (cyclicDecoder i j)).val = N-1 := by
      let x := cyclicDecoder i j
      change (x + x.rev).val = N-1
      rw [Fin.val_add, Fin.val_rev, Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨fun h => h ▸ htop, fun h => (perm i j).injective (Fin.ext (htop.trans h.symm))⟩
  choose G hG using fun i j k : Fin N => repunit_digit hN hmB (i.val+j.val+k.rev.val)
  let E (i j k : Fin N) := repunitError N B (perm i j k).val
  refine ⟨cyclic_repunit_pos hN, fun i => (B:ℝ)^i.val, fun j => (B:ℝ)^j.val,
    fun k => (B:ℝ)^k.rev.val / cyclicRepunit N B,
    fun i j k => (B:ℤ)^(i.val+j.val+k.rev.val), G, E, ?_, ?_, ?_⟩
  · intro i j k
    rw [← mul_div_assoc, ← pow_add, ← pow_add, Int.cast_pow, Int.cast_natCast]
  · intro i j k
    rw [← mul_div_assoc, ← pow_add, ← pow_add, hG, ← hval]
    simp only [hdecode, E, repunitError]
    rw [add_comm, sub_add_cancel]
  · have hrow (i j : Fin N) : (∑ k, E i j k ^ 2) ≤ ε^2 := by
      unfold E
      rw [Equiv.sum_comp (perm i j) (fun k => (repunitError N B k.val)^2)]
      exact (repunit_energy_base hN (by omega : 0 < B)).trans hε
    calc
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ε^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hrow i j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end TongWorld.ArithmeticCuts
