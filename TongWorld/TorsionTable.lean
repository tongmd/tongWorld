import TongWorld.DeformedProduct
import TongWorld.DeformedStep
import TongWorld.DeformedCycle
import TongWorld.CyclicCoordinates
import TongWorld.TorsionSize

/-! # Prescribing the mass of the invariant row -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m L P : ℕ}

/-- Each adjusted cyclic weight contributes exactly its gcd with m,
up to a factor prime to L. Simultaneously preserve the table modulo P. -/
theorem torsion_table (hm : 2 ≤ m) (hL : 0 < L) (hP : Nat.Coprime P (m*L)) (hp : 0 < P) :
    ∃ b q : ℕ, 0 < b ∧ b = torsionSize I m * q ∧ Nat.Coprime q L ∧
      DeformedTable I (m*P) b := by
  obtain ⟨k,n,hn,⟨e⟩⟩ := cyclic_equiv I
  obtain ⟨g,hg,hb⟩ := cyclic_generators n hn e
  obtain ⟨h,hd,h1,q,hq,hc⟩ := deformation_steps n hn hm hL hP hp
  letI (i : Fin k) : NeZero (n i) := ⟨(hn i).ne'⟩
  rw [torsion_size_eq n g hn hg hb m]
  refine ⟨_,q,Finset.prod_pos (fun i _ => Nat.add_pos_left (hn i) _),hq,hc,?_⟩
  apply deformed_transport e
  exact deformed_product (fun j => ZMod (n j)) _ (fun j => n j+h j)
    (fun j => deformed_cycle (hd j) (h1 j))

omit [Fintype I] in
/-- Read the lifted table at either of its prescribed moduli. -/
theorem deformed_reduce {M : ℕ} (h : m ∣ M) (R : I → Matrix I I ℤ)
    (hr : ∀ i j k, (R i j k:ZMod M) = if j+i=k then 1 else 0) (i j k : I) :
    (R i j k:ZMod m) = if j+i=k then 1 else 0 := by
  have hd : (M:ℤ) ∣ R i j k - (if j+i=k then 1 else 0) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hr,apply_ite Int.cast])
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((Int.natCast_dvd_natCast.mpr h).trans hd)
  simpa only [Int.cast_sub,apply_ite Int.cast,Int.cast_one,Int.cast_zero,sub_eq_zero] using hz

end TongWorld.ArithmeticCuts
