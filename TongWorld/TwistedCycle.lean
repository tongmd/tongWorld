import TongWorld.TwistedTable
import TongWorld.ShiftRoots
import TongWorld.ShiftSpectrum
import TongWorld.ShiftWrap

/-! # Real decompositions of cyclic translations with an arbitrary carry -/

namespace TongWorld.ArithmeticCuts

/-- The weight on wraparound can be any integer, even a nonunit.
The lift uses powers of the same real diagonalizable matrix. -/
theorem twisted_cycle {n m : ℕ} [NeZero n] (hm : 2 ≤ m) (z : ℤ) :
    TwistedTable (ZMod n) m (fun x y => if n ≤ x.val+y.val then z else 1) := by
  obtain ⟨d,x,hd,hx,hp⟩ := shift_roots (NeZero.pos n) hm z
  let e := Fintype.equivFinOfCardEq (ZMod.card n)
  let D := fun i : ZMod n => d (e i)
  have hr (j : Fin n) : ∏ i : ZMod n, (x j - (D i:ℝ)) = (z:ℝ) :=
    (e.prod_comp (fun i => x j - (d i:ℝ))).trans (hp j)
  obtain ⟨b,c,h⟩ := shift_spectrum D z x hx hr
  let A := Matrix.of (fun i j : ZMod n => (if i+1=j then (if j=0 then z else 1) else 0) +
    (if i=j then D i else 0))
  refine ⟨fun l i => x (e l)^i.val,fun l => b (e l),fun l => c (e l),
    fun i j k => (A^i.val) j k,fun i j k => ?_,shift_wrap D z (fun i => hd (e i))⟩
  exact (e.sum_comp (fun l => x l^i.val * b l j * c l k)).trans (h i.val j k).symm

end TongWorld.ArithmeticCuts
