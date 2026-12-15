import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Ring.Equiv

/-! # Independent cyclic coordinates on a finite abelian group -/

namespace TongWorld.ArithmeticCuts

/-- Transport the coordinate unit vectors back to the group. Reading any
coordinate of the resulting sum just reduces its coefficient modulo n i. -/
theorem cyclic_generators {I : Type*} [AddCommGroup I] {k : ℕ}
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (e : I ≃+ ∀ i, ZMod (n i)) :
    ∃ g : Fin k → I, (∀ i, n i • g i = 0) ∧
      Function.Bijective (fun r : ∀ i, Fin (n i) => ∑ i, (r i).val • g i) := by
  let g (i : Fin k) := e.symm (Pi.single i 1)
  have hg (i : Fin k) : e (g i) = Pi.single i 1 := e.apply_symm_apply _
  have hsum (r : ∀ i, Fin (n i)) (i : Fin k) :
      e (∑ j, (r j).val • g j) i = ((r i).val:ZMod (n i)) := by
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [map_nsmul,hg,Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one]
    · intro j _ hji
      rw [map_nsmul,hg,Pi.smul_apply,Pi.single_eq_of_ne hji.symm,smul_zero]
  refine ⟨g,?_,?_,?_⟩
  · intro i
    apply e.injective
    rw [map_nsmul,hg,map_zero]
    funext j
    rw [Pi.smul_apply,Pi.zero_apply]
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    · rw [Pi.single_eq_of_ne h,smul_zero]
  · intro r s hrs
    funext i
    apply Fin.ext
    have h := congrArg (fun x => e x i) hrs
    dsimp only at h
    rw [hsum,hsum] at h
    simpa only [ZMod.val_natCast_of_lt (r i).isLt,ZMod.val_natCast_of_lt (s i).isLt] using
      congrArg ZMod.val h
  · letI (i : Fin k) : NeZero (n i) := ⟨(hn i).ne'⟩
    intro x
    refine ⟨fun i => ⟨(e x i).val,ZMod.val_lt _⟩,e.injective ?_⟩
    funext i
    rw [hsum]
    exact ZMod.natCast_zmod_val _

/-- A finite product of positive cyclic factors. -/
theorem cyclic_equiv (I : Type*) [Fintype I] [AddCommGroup I] :
    ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, 0 < n i) ∧ Nonempty (I ≃+ ∀ i, ZMod (n i)) := by
  obtain ⟨J,inst,f,hf,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' I
  let σ := Fintype.equivFin J
  let n (i : Fin (Fintype.card J)) := f (σ.symm i)
  have hn (i) : 0 < n i := Nat.zero_lt_one.trans (hf _)
  let E : I ≃+ ∀ i, ZMod (n i) := (e.trans (DirectSum.addEquivProd _)).trans
    (RingEquiv.piCongrLeft' (fun j => ZMod (f j)) σ).toAddEquiv
  exact ⟨_,n,hn,⟨E⟩⟩

/-- Every element is represented by exactly one tuple of exponents
in the indicated finite ranges. The trivial group allows an empty tuple. -/
theorem cyclic_coordinates (I : Type*) [Fintype I] [AddCommGroup I] :
    ∃ (k : ℕ) (n : Fin k → ℕ) (g : Fin k → I), (∀ i, 0 < n i) ∧
      (∀ i, n i • g i = 0) ∧
      Function.Bijective (fun r : ∀ i, Fin (n i) => ∑ i, (r i).val • g i) := by
  obtain ⟨k,n,hn,⟨E⟩⟩ := cyclic_equiv I
  obtain ⟨g,hg,hbij⟩ := cyclic_generators n hn E
  exact ⟨k,n,g,hn,hg,hbij⟩

end TongWorld.ArithmeticCuts
