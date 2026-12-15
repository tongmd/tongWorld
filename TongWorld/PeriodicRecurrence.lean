import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-! # A short integral recurrence for the centered periodic spike -/

namespace TongWorld.ArithmeticCuts

private theorem periodic_spike_sum (n d k : ℕ) :
    (∑ i : Fin (n+1), if (↑(k+i.val) : ZMod (n+1)) = 0 then (d:ℤ) else 0) = d := by
  let e := (ZMod.finEquiv (n+1)).toEquiv.trans (Equiv.addLeft (k : ZMod (n+1)))
  have h (i : Fin (n+1)) : (↑(k+i.val) : ZMod (n+1)) = e i := by
    rw [Nat.cast_add]
    exact congrArg ((k : ZMod (n+1)) + ·) (ZMod.natCast_zmod_val ((ZMod.finEquiv (n+1)) i))
  simp_rw [h]
  exact (e.sum_comp (fun i => if i = 0 then (d:ℤ) else 0)).trans (by simp)

/-- The sum over a period is constant. Correcting the first coefficient
by the negative of this constant gives a recurrence modulo md. -/
theorem periodic_recurrence {n m d : ℕ} (hn : 0 < n) (hd : d ≡ (n+1) [MOD m]) :
    ∃ c : Fin n → ℤ, ∀ k : ℕ,
      (let F := fun t : ℕ => (if (t : ZMod (n+1)) = 0 then (d:ℤ) else 0) - 1
       F (k+n) ≡ ∑ i : Fin n, c i * F (k+i.val) [ZMOD ((m*d:ℕ):ℤ)]) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let C : ℤ := (↑(n+1:ℕ):ℤ) - d
  have hc : (m:ℤ) ∣ C := (Int.natCast_modEq_iff.mpr hd).dvd
  refine ⟨fun i => (if i = 0 then C else 0) - 1,fun k => ?_⟩
  let F := fun t : ℕ => (if (t : ZMod (n+1)) = 0 then (d:ℤ) else 0) - 1
  have hs : (∑ i : Fin n, F (k+i.val)) + F (k+n) = -C := by
    have h : (∑ i : Fin (n+1), F (k+i.val)) = -C := by
      unfold F C
      rw [Finset.sum_sub_distrib,periodic_spike_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one,neg_sub]
    rw [Fin.sum_univ_castSucc] at h
    exact h
  have he : (∑ i : Fin n, ((if i = 0 then C else 0) - 1) * F (k+i.val)) =
      C * F k - ∑ i : Fin n, F (k+i.val) := by
    simp [sub_mul,ite_mul,Finset.sum_sub_distrib]
  apply Int.modEq_iff_dvd.mpr
  rw [he,sub_sub,hs,sub_neg_eq_add,← mul_add_one]
  have hf : (d:ℤ) ∣ F k + 1 := by
    unfold F
    rw [sub_add_cancel]
    split <;> simp
  rw [Int.natCast_mul]
  exact mul_dvd_mul hc hf

end TongWorld.ArithmeticCuts
