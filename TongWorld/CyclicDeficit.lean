import TongWorld.PeriodicRecurrence
import TongWorld.RecurrenceTensor
import TongWorld.DeficitTransfer
import TongWorld.MultiTransport

/-! # A full progression for cyclic addition with one term removed -/

namespace TongWorld.ArithmeticCuts

/-- The centered spike has period n+1 and a recurrence of length n
modulo md. After lifting it, the uniform correction has size 1/d. -/
theorem cyclic_deficit {n m d : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hd : 0 < d)
    (hr : d ≡ n+1 [MOD m]) {ε : ℝ} (he : ((n:ℝ)+1) ≤ ((d:ℝ)*ε)^2) :
    MultiFeasible (fun i j : ZMod (n+1) => i+j) m n d ε := by
  let F (t : ℕ) := (if (t : ZMod (n+1)) = 0 then (d:ℤ) else 0) - 1
  obtain ⟨c,hc⟩ := periodic_recurrence hn hr
  have hl := recurrence_cp (I := ZMod 1 × ZMod (n+1)) hn
    (Nat.mul_pos (by omega : 0 < m) hd) c F hc
    (fun i => i.2.val) (fun j => j.2.val) (fun k => (-k.2).val)
  let p : ZMod 1 → ZMod 1 → ZMod (n+1) := fun _ _ => 0
  have hcard : (Fintype.card (ZMod (n+1)):ℝ) ≤ ((d:ℝ)*ε)^2 := by
    rw [ZMod.card,Nat.cast_add,Nat.cast_one]
    exact he
  have hz (x y z : ZMod 1) : x+y = z ↔ True := iff_true_intro (Subsingleton.elim _ _)
  let e := Equiv.uniqueProd (ZMod (n+1)) (ZMod 1)
  refine multi_reindex e (D := fun i j => (i.1+j.1,i.2+j.2+p i.1 j.1))
    (fun i j => (add_zero (i.2+j.2)).symm) (deficit_transfer p hd hcard ?_)
  simpa only [F,Nat.cast_add,ZMod.natCast_zmod_val,add_neg_eq_zero,
    p,add_zero,Prod.ext_iff,hz,true_and,if_true] using hl

end TongWorld.ArithmeticCuts
