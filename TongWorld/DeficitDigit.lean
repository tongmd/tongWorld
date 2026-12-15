import TongWorld.RecurrenceTensor
import TongWorld.SpacedRecurrence
import TongWorld.MixedCoordinates

/-! # Removing all low-digit modes of a cyclic addition table -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} {a b M d : ℕ} [NeZero a] [NeZero b]

/-- The difference between a weighted cyclic spike and its reduction
to a low digit has a recurrence shorter by exactly a positions. -/
theorem deficit_digit (hM : 0 < M) (hd : b = 1 → d = 1)
    (hv : (M:ℤ) ∣ ((d:ℤ)-b)*d) (x : I → ZMod a) (u : I → ZMod b) :
    let f := fun i => mixedDigit (x i) (u i)
    ResidueCP M (a*b-a) (fun i j k =>
      (if f i+f j=f k then (d:ℤ) else 0) - (if x i+x j=x k then 1 else 0)) := by
  intro f
  let π := ZMod.castHom (dvd_mul_right a b) (ZMod a)
  have hf (i : I) : π (f i) = x i := mixed_digit_reduce _ _
  by_cases hb : b = 1
  · have hi : Function.Injective π := by
      have hs : Function.Surjective π := fun y => ⟨mixedDigit y 0,mixed_digit_reduce _ _⟩
      exact ((Fintype.bijective_iff_surjective_and_card π).mpr
        ⟨hs,by rw [ZMod.card,ZMod.card,hb,mul_one]⟩).injective
    refine ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,by simp,?_⟩
    intro i j k
    have hiff : f i + f j = f k ↔ x i + x j = x k := by
      simpa only [map_add,hf] using
        (show f i + f j = f k ↔ π (f i + f j) = π (f k) from hi.eq_iff.symm)
    simp only [hd hb,Nat.cast_one,hiff,sub_self,Int.ModEq.refl]
  have hb' : 2 ≤ b := by have := NeZero.pos b; omega
  have hn : 0 < a*b-a := Nat.sub_pos_of_lt
    (by simpa using Nat.mul_lt_mul_of_pos_left hb' (NeZero.pos a))
  let F := fun t : ℕ => (if (t : ZMod (a*b)) = 0 then (d:ℤ) else 0) -
    (if (t : ZMod a) = 0 then 1 else 0)
  obtain ⟨c,hc⟩ := spaced_recurrence (d := d) (NeZero.pos a) hb' hv
  have ht := recurrence_cp hn hM c F hc (fun i => (f i).val) (fun j => (f j).val)
    (fun k => (-f k).val)
  have hl (y : ZMod (a*b)) : (y.val : ZMod a) = π y := by
    simpa only [map_natCast] using congrArg π (ZMod.natCast_zmod_val y)
  simpa only [F,Nat.cast_add,ZMod.natCast_zmod_val,hl,map_neg,hf,
    add_neg_eq_zero] using ht

end TongWorld.ArithmeticCuts
