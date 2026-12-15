import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-! # Spaced recurrences for a cyclic table with a subgroup correction -/

namespace TongWorld.ArithmeticCuts

private theorem spaced_spike (a b d k : ℕ) (ha : 0 < a) :
    (∑ i : Fin (b+1), if a*(b+1) ∣ k+a*i.val then (d:ℤ) else 0) =
      if a ∣ k then (d:ℤ) else 0 := by
  by_cases hk : a ∣ k
  · rw [if_pos hk]
    obtain ⟨t,rfl⟩ := hk
    let e := (ZMod.finEquiv (b+1)).toEquiv.trans (Equiv.addLeft (t : ZMod (b+1)))
    have h (i : Fin (b+1)) : a*(b+1) ∣ a*t+a*i.val ↔ e i = 0 := by
      rw [← mul_add,Nat.mul_dvd_mul_iff_left ha,← ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_add]
      have hv : (i.val : ZMod (b+1)) = (ZMod.finEquiv (b+1)) i :=
        ZMod.natCast_zmod_val ((ZMod.finEquiv (b+1)) i)
      rw [hv]
      rfl
    simp_rw [h]
    exact (e.sum_comp (fun i => if i = 0 then (d:ℤ) else 0)).trans (by simp)
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun i _ => if_neg fun hi => hk ?_
    exact (Nat.dvd_add_iff_left (dvd_mul_right a i.val)).mpr ((dvd_mul_right a _).trans hi)

/-- Of the previous ab−a values, use only those at distance a apart.
The extra coefficient at zero cancels the sum over the full orbit. -/
theorem spaced_recurrence {a b M d : ℕ} (ha : 0 < a) (hb : 2 ≤ b)
    (h : (M:ℤ) ∣ ((d:ℤ)-b)*d) :
    ∃ c : Fin (a*b-a) → ℤ, ∀ k : ℕ,
      (let F := fun t : ℕ => (if (t : ZMod (a*b)) = 0 then (d:ℤ) else 0) -
         (if (t : ZMod a) = 0 then 1 else 0)
       F (k+(a*b-a)) ≡ ∑ i : Fin (a*b-a), c i * F (k+i.val) [ZMOD (M:ℤ)]) := by
  obtain _ | b := b
  · contradiction
  let N := a*(b+1)-a
  have hn : N = a*b := by simp [N,Nat.mul_succ]
  letI : NeZero N := ⟨by rw [hn]; exact (Nat.mul_pos ha (by omega : 0 < b)).ne'⟩
  let u (j : Fin b) : Fin N := ⟨a*j.val,by rw [hn]; exact Nat.mul_lt_mul_of_pos_left j.isLt ha⟩
  let C : ℤ := (d:ℤ) - (↑(b+1:ℕ):ℤ)
  let F (t : ℕ) : ℤ := (if a*(b+1) ∣ t then (d:ℤ) else 0) - (if a ∣ t then 1 else 0)
  let c (i : Fin N) := (∑ j, if i = u j then (1:ℤ) else 0) + (if i = 0 then C else 0)
  refine ⟨fun i => -c i,fun k => ?_⟩
  simp only [ZMod.natCast_zmod_eq_zero_iff_dvd]
  have hs : (∑ j : Fin b, F (k+(u j).val)) + F (k+N) = C * (if a ∣ k then 1 else 0) := by
    have ht : (∑ j : Fin (b+1), F (k+a*j.val)) = C * (if a ∣ k then 1 else 0) := by
      unfold F C
      rw [Finset.sum_sub_distrib,spaced_spike a b d k ha]
      have he (j : Fin (b+1)) : a ∣ k+a*j.val ↔ a ∣ k :=
        (Nat.dvd_add_iff_left (dvd_mul_right _ _)).symm
      simp_rw [he]
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      split <;> simp
    rw [Fin.sum_univ_castSucc] at ht
    change (∑ j : Fin b, F (k+a*j.val)) + F (k+N) = _
    rw [hn]
    exact ht
  have hc : (∑ i : Fin N, c i * F (k+i.val)) =
      (∑ j : Fin b, F (k+(u j).val)) + C * F k := by
    simp only [c,add_mul,Finset.sum_add_distrib,Finset.sum_mul,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  change F (k+N) ≡ ∑ i : Fin N, -c i * F (k+i.val) [ZMOD (M:ℤ)]
  apply Int.modEq_iff_dvd.mpr
  simp only [neg_mul,Finset.sum_neg_distrib,hc]
  rw [neg_sub_left,← add_assoc,add_comm (F (k+N)),hs,← mul_add,add_comm _ (F k)]
  unfold F
  rw [sub_add_cancel]
  apply dvd_neg.mpr
  split
  · exact h
  · simp

end TongWorld.ArithmeticCuts
