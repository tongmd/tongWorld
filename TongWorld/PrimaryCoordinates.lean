import TongWorld.CyclicCoordinates
import TongWorld.TorsionSize

/-! # Counting torsion in primary cyclic coordinates -/

namespace TongWorld.ArithmeticCuts

/-- Drop the coordinates with zero exponent. Their group is trivial,
so extension by zero is inverse to restriction. -/
private def primaryRestrict {J : Type*} (p e : J → ℕ) :
    (∀ j, ZMod (p j ^ e j)) ≃+ (∀ j : {i // e i ≠ 0}, ZMod (p j.val ^ e j.val)) where
  toFun x j := x j.val
  invFun y j := if h : e j ≠ 0 then y ⟨j,h⟩ else 0
  left_inv x := by
    funext j
    by_cases h : e j ≠ 0
    · simp only [dif_pos h]
    · have hz : e j = 0 := not_ne_iff.mp h
      exact (ZMod.subsingleton_iff.mpr (by rw [hz,pow_zero] : p j ^ e j = 1)).elim _ _
  right_inv y := by
    funext j
    simp only [dif_pos j.property]
  map_add' _ _ := rfl

/-- One decomposition into nontrivial cyclic prime powers computes
the size of the multiplication kernel for every multiplier. -/
theorem primary_coordinates (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I] :
    ∃ (k : ℕ) (p e : Fin k → ℕ), (∀ i, (p i).Prime) ∧ (∀ i, 0 < e i) ∧
      Nonempty (I ≃+ ∀ i, ZMod (p i ^ e i)) ∧
      ∀ m : ℕ, torsionSize I m = ∏ i, Nat.gcd (p i ^ e i) m := by
  obtain ⟨J,inst,P,hP,E,⟨a⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite I
  let K := {j : J // E j ≠ 0}
  let σ := Fintype.equivFin K
  let p (i : Fin (Fintype.card K)) := P (σ.symm i).val
  let e (i : Fin (Fintype.card K)) := E (σ.symm i).val
  let b := (a.trans (DirectSum.addEquivProd _)).trans (primaryRestrict P E)
  let f : I ≃+ ∀ i, ZMod (p i ^ e i) := b.trans
    (RingEquiv.piCongrLeft' (fun j : K => ZMod (P j.val ^ E j.val)) σ).toAddEquiv
  have hp (i) : (p i).Prime := hP _
  have he (i) : 0 < e i := Nat.pos_of_ne_zero (σ.symm i).property
  have hn (i) : 0 < p i ^ e i := pow_pos (hp i).pos _
  obtain ⟨g,hg,hbij⟩ := cyclic_generators (fun i => p i ^ e i) hn f
  exact ⟨_,p,e,hp,he,⟨f⟩,torsion_size_eq _ g hn hg hbij⟩

end TongWorld.ArithmeticCuts
