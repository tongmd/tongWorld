import TongWorld.ResidueBinomial
import TongWorld.ResidueMaps
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Pulling the cyclic table back to a top coefficient -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {n p t : ℕ} [NeZero n]

private def cyclicIndex (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun i := ⟨i.val,i.val_lt⟩
  invFun x := x.val
  left_inv i := ZMod.natCast_zmod_val i
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

private theorem choose_inverse (e : ZMod n ≃ Fin n) :
    ∃ U : Fin n → ZMod n → ℤ, ∀ i j : Fin n,
      (∑ k, U i k * ((e k).val.choose j.val:ℤ)) = if i=j then 1 else 0 := by
  let W : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => i.val.choose j.val
  have hl : W.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have h : i.val < j.val := hij
    simp [W,Nat.choose_eq_zero_of_lt h]
  have hd : IsUnit W.det := by
    rw [W.det_of_lowerTriangular hl]
    simp [W]
  refine ⟨fun i k => W⁻¹ i (e k),fun i j => ?_⟩
  calc
    _ = (W⁻¹ * W) i j := e.sum_comp (fun k => W⁻¹ i k * W k j)
    _ = _ := by rw [W.nonsing_inv_mul hd,Matrix.one_apply]

/-- Inverse Pascal matrices are fixed before choosing the denominator. -/
theorem koszul_coordinates (hp : p.Prime) (hn : n = p^t) :
    ∃ U V : Fin n → ZMod n → ℤ, ∀ i j k,
      modeChange (fun x y z : ZMod n => if x+y=z then 1 else 0) U U V i j k ≡
        topSum (n-1) i j k [ZMOD (p:ℤ)] := by
  let e := cyclicIndex n
  let f := ((Equiv.neg (ZMod n)).trans (Equiv.addRight (-1))).trans e
  obtain ⟨U,hU⟩ := choose_inverse e
  obtain ⟨V,hV⟩ := choose_inverse f
  let A : ZMod n → Fin n → ℤ := fun i j => i.val.choose j.val
  let C : ZMod n → Fin n → ℤ := fun i => A (-i-1)
  have hV' : ∀ i j, (∑ k, V i k * C k j) = if i=j then 1 else 0 := by
    unfold C
    simp only [sub_eq_add_neg]
    exact hV
  have hU' : ∀ i j, (∑ k, U i k * A k j) = if i=j then 1 else 0 := hU
  refine ⟨U,V,fun i j k => ?_⟩
  have h : ∀ x y z, (if x+y=z then (1:ℤ) else 0) ≡
      modeChange (topSum (n-1)) A A C x y z [ZMOD (p:ℤ)] :=
    fun x y z => (residue_binomial_entries hp hn x y z).symm
  refine (mode_change_congr h (A:=U) (B:=U) (C:=V)
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => Int.ModEq.refl _)
    (fun _ _ => Int.ModEq.refl _) i j k).trans ?_
  rw [mode_change_comp]
  simp only [hU',hV']
  simp [modeChange,ite_mul,mul_ite]

end TongWorld.ArithmeticCuts
