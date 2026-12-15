import TongWorld.TorsionSize
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Sum

/-! # Matching primary factors and transporting torsion counts -/

namespace TongWorld.ArithmeticCuts

/-- Equal multiplicities of the pairs of bases and exponents suffice
to reindex the corresponding product of cyclic groups. -/
theorem primary_equiv {J K : Type*} [Fintype J] [Fintype K] (p e : J → ℕ) (q f : K → ℕ)
    (h : ∀ v : ℕ × ℕ, Fintype.card {i : J // (p i,e i) = v} =
      Fintype.card {i : K // (q i,f i) = v}) :
    Nonempty ((∀ i, ZMod (p i ^ e i)) ≃+ ∀ i, ZMod (q i ^ f i)) := by
  let a (j : J) := (p j,e j)
  let b (k : K) := (q k,f k)
  let E (v : ℕ × ℕ) : {j // a j = v} ≃ {k // b k = v} := Fintype.equivOfCardEq (h v)
  let σ : J ≃ K := ((Equiv.sigmaFiberEquiv a).symm.trans
    (Equiv.sigmaCongrRight E)).trans (Equiv.sigmaFiberEquiv b)
  have hs (k : K) : a (σ.symm k) = b k := ((E (b k)).symm ⟨k,rfl⟩).property
  have hn (k : K) : p (σ.symm k) ^ e (σ.symm k) = q k ^ f k :=
    congrArg (fun v : ℕ × ℕ => v.1 ^ v.2) (hs k)
  exact ⟨((RingEquiv.piCongrLeft' (fun j => ZMod (p j ^ e j)) σ).trans
    (RingEquiv.piCongrRight fun k => ZMod.ringEquivCongr (hn k))).toAddEquiv⟩

/-- An additive isomorphism identifies the two kernels of multiplication by m. -/
theorem torsion_equiv {I K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype K] [DecidableEq K] [AddCommGroup K] (e : I ≃+ K) (m : ℕ) :
    torsionSize I m = torsionSize K m := by
  unfold torsionSize
  refine Fintype.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro i
  change m • i = 0 ↔ m • e i = 0
  rw [← map_nsmul,e.map_eq_zero_iff]

end TongWorld.ArithmeticCuts
