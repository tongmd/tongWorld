import TongWorld.GridEnergy
import TongWorld.CenteredResidue

/-! # A finite integer test for grid feasibility -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Search over three residue vectors. Each residual is then chosen
independently to minimize its squared contribution to the error. -/
def finiteGridEnergy (D : I → I → I) (m d t : ℕ) : Prop :=
  ∃ a b c : I → Fin (m*d),
    (t:ℤ)^2*(∑ i, ∑ j, ∑ k, centeredResidue (m*d)
      ((if D i j = k then (d:ℤ) else 0) -
        ((a i).val:ℤ)*((b j).val:ℤ)*((c k).val:ℤ)) ^ 2) ≤
      (d:ℤ)^2*(Fintype.card I:ℤ)^2

instance (D : I → I → I) (m d t : ℕ) : Decidable (finiteGridEnergy D m d t) := by
  unfold finiteGridEnergy
  infer_instance

/-- Reduction of the factors modulo md preserves the congruences.
Centering weakly decreases the energy, and the centered errors themselves
witness the reverse implication. -/
theorem finite_energy_iff (D : I → I → I) {m d t : ℕ} (hm : 0 < m) (hd : 0 < d) :
    GridEnergy D m d t ↔ finiteGridEnergy D m d t := by
  constructor
  · rintro ⟨a,b,c,F,hF,hE⟩
    have hM := Nat.mul_pos hm hd
    letI : NeZero (m*d) := ⟨hM.ne'⟩
    let rep (x : ℤ) : Fin (m*d) := ⟨(x:ZMod (m*d)).val,ZMod.val_lt _⟩
    have hr (x : ℤ) : ((rep x).val:ZMod (m*d)) = x := ZMod.natCast_zmod_val _
    refine ⟨fun i => rep (a i),fun j => rep (b j),fun k => rep (c k),le_trans ?_ hE⟩
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => centered_min hM ?_
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hF i j k)
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,hr] using h
  · rintro ⟨a,b,c,hE⟩
    let F (i j k : I) := centeredResidue (m*d)
      ((if D i j = k then (d:ℤ) else 0) -
        ((a i).val:ℤ)*((b j).val:ℤ)*((c k).val:ℤ))
    exact ⟨fun i => (a i).val,fun j => (b j).val,fun k => (c k).val,F,
      fun _ _ _ => centered_mod _ _,hE⟩

end TongWorld.ArithmeticCuts
