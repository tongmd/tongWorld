import TongWorld.DeficitDigit
import TongWorld.DeficitTransfer
import TongWorld.DeficitWeights
import TongWorld.ResidueTensor

/-! # Telescoping over cyclic factors at a prescribed rank deficit -/

namespace TongWorld.ArithmeticCuts

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The high and low spikes have respective lengths a b and a in each
coordinate. The length of their tensor difference telescopes. -/
theorem deficit_product (a b : J → ℕ) [∀ t, NeZero (a t)] [∀ t, NeZero (b t)]
    {M : ℕ} (hM : 2 ≤ M) (D : J → ℕ) (hd : ∀ t, b t = 1 → D t = 1)
    (hv : ∀ t, (M:ℤ) ∣ ((D t:ℤ)-b t)*D t) :
    let X := ∀ t, ZMod (a t)
    let Y := ∀ t, ZMod (b t)
    let p := fun (x y : X) (t : J) => if a t ≤ (x t).val+(y t).val then (1:ZMod (b t)) else 0
    ResidueCP M ((∏ t, a t*b t) - ∏ t, a t) (fun x y z : X × Y =>
      (if (x.1+y.1,x.2+y.2+p x.1 y.1) = z then (↑(∏ t, D t):ℤ) else 0) -
      (if x.1+y.1=z.1 then 1 else 0)) := by
  let X := ∀ t, ZMod (a t)
  let Y := ∀ t, ZMod (b t)
  let p := fun (x y : X) (t : J) => if a t ≤ (x t).val+(y t).val then (1:ZMod (b t)) else 0
  let f := fun t (x : X × Y) => mixedDigit (x.1 t) (x.2 t)
  let A := fun t (x y z : X × Y) => if f t x+f t y=f t z then (D t:ℤ) else 0
  let B := fun (t : J) (x y z : X × Y) => if x.1 t+y.1 t=z.1 t then (1:ℤ) else 0
  have ht := residue_tensor (fun t => a t*b t) a (fun t => Nat.le_mul_of_pos_right _ (NeZero.pos _))
    A B (fun t => spike_cp hM (D t) (f t))
    (fun t => spike_cp hM 1 (fun x : X × Y => x.1 t))
    (fun t => deficit_digit (by omega : 0 < M) (hd t) (hv t)
      (fun x : X × Y => x.1 t) (fun x => x.2 t))
  have eq (x y z : X × Y) : (∀ t, f t x + f t y = f t z) ↔ (x.1+y.1,x.2+y.2+p x.1 y.1) = z := by
    constructor
    · intro h
      have hh (t : J) : (x.1 t + y.1 t,x.2 t + y.2 t + p x.1 y.1 t) = (z.1 t,z.2 t) :=
        mixed_digit_injective ((mixed_carry _ _ _ _).symm.trans (h t))
      exact Prod.ext (funext fun t => congrArg Prod.fst (hh t)) (funext fun t => congrArg Prod.snd (hh t))
    · rintro rfl t
      exact mixed_carry _ _ _ _
  have he (x y z : X × Y) : (∏ t, A t x y z) =
      (if (x.1+y.1,x.2+y.2+p x.1 y.1) = z then (↑(∏ t, D t):ℤ) else 0) := by
    simp only [A,Fintype.prod_ite_zero,eq,Nat.cast_prod]
  have hl (x y z : X × Y) : (∏ t, B t x y z) = (if x.1+y.1=z.1 then 1 else 0) := by
    have hh : (∀ t, x.1 t + y.1 t = z.1 t) ↔ x.1+y.1=z.1 := ⟨fun h => funext h,fun h t => congrFun h t⟩
    by_cases h : x.1+y.1=z.1
    · rw [if_pos h]
      exact Finset.prod_eq_one (fun t _ => if_pos (hh.mpr h t))
    · rw [if_neg h]
      have he' := mt hh.mp h
      push_neg at he'
      obtain ⟨t,ht'⟩ := he'
      exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht')
  simpa only [he,hl] using ht

end TongWorld.ArithmeticCuts
