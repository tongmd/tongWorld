import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.BigOperators

/-! # Extracting a primary cyclic factor of a finite abelian group -/

namespace TongWorld.ArithmeticCuts

theorem block_prime_factor_dvd (G : Type*) [Fintype G] [AddCommGroup G] {p : ℕ}
    (hp : p.Prime) (hd : p ∣ Fintype.card G) :
    ∃ (t : ℕ) (K : Type) (_ : Fintype K) (_ : AddCommGroup K),
      0 < t ∧ p^t ∣ Fintype.card G ∧ Nonempty (G ≃+ ZMod (p^t) × K) := by
  classical
  obtain ⟨J,inst,q,hq,e,⟨a⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  letI (j : J) : NeZero (q j ^ e j) := ⟨(pow_pos (hq j).pos _).ne'⟩
  let b : G ≃+ ∀ j, ZMod (q j ^ e j) := a.trans (DirectSum.addEquivProd _)
  have hcard : Fintype.card G = ∏ j, q j ^ e j := by
    rw [Fintype.card_congr b.toEquiv, Fintype.card_pi]
    simp only [ZMod.card]
  rw [hcard] at hd
  obtain ⟨j,hj,hdiv⟩ := (hp.prime.dvd_finset_prod_iff _).mp hd
  have ht : 0 < e j := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at hdiv
    exact hp.not_dvd_one hdiv
  have heq : p = q j := (Nat.prime_dvd_prime_iff_eq hp (hq j)).mp (hp.dvd_of_dvd_pow hdiv)
  let K := ∀ i : {i : J // i ≠ j}, ZMod (q i.val ^ e i.val)
  let c : (∀ i, ZMod (q i ^ e i)) ≃+ ZMod (q j ^ e j) × K :=
    { Equiv.piSplitAt j (fun i => ZMod (q i ^ e i)) with map_add' := fun _ _ => rfl }
  refine ⟨e j,K,inferInstance,inferInstance,ht,?_,?_⟩
  · rw [hcard, heq]
    exact Finset.dvd_prod_of_mem _ hj
  · rw [heq]
    exact ⟨b.trans c⟩

theorem block_prime_factor (G : Type*) [Fintype G] [AddCommGroup G] {p : ℕ}
    (hp : p.Prime) (hd : p ∣ Fintype.card G) :
    ∃ (t : ℕ) (K : Type) (_ : Fintype K) (_ : AddCommGroup K),
      0 < t ∧ Nonempty (G ≃+ ZMod (p^t) × K) := by
  obtain ⟨t,K,hK,hg,ht,_,e⟩ := block_prime_factor_dvd G hp hd
  exact ⟨t,K,hK,hg,ht,e⟩

end TongWorld.ArithmeticCuts
