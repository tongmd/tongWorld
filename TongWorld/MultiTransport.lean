import TongWorld.MultiMerge

/-! # Changing coordinates and grids for sums of products -/

namespace TongWorld.ArithmeticCuts

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {m R d L r : ℕ} {ε : ℝ} {D : I → I → I}

/-- Reindexing all three modes preserves the error and the denominator. -/
theorem multi_reindex {F : K → K → K} (e : I ≃ K)
    (hF : ∀ i j, F (e i) (e j) = e (D i j))
    (h : MultiFeasible D m R d ε) : MultiFeasible F m R d ε := by
  obtain ⟨hd,a,b,c,A,G,E,ha,hg,hE⟩ := h
  refine ⟨hd,fun l => a l ∘ e.symm,fun l => b l ∘ e.symm,fun l => c l ∘ e.symm,
    fun i j k => A (e.symm i) (e.symm j) (e.symm k),
    fun i j k => G (e.symm i) (e.symm j) (e.symm k),
    fun i j k => E (e.symm i) (e.symm j) (e.symm k),
    fun i j k => ha (e.symm i) (e.symm j) (e.symm k),?_,?_⟩
  · intro i j k
    have hh : F i j = k ↔ D (e.symm i) (e.symm j) = e.symm k := by
      simpa only [← hF,Equiv.apply_symm_apply] using
        (show e (D (e.symm i) (e.symm j)) = e (e.symm k) ↔
          D (e.symm i) (e.symm j) = e.symm k from e.injective.eq_iff)
    simpa only [Function.comp_apply,hh] using hg (e.symm i) (e.symm j) (e.symm k)
  · rw [Fintype.card_congr e.symm]
    refine le_trans (le_of_eq ?_) hE
    rw [← e.symm.sum_comp (fun i => ∑ j, ∑ k, E i j k ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.symm.sum_comp (fun j => ∑ k, E (e.symm i) j k ^ 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact e.symm.sum_comp (fun k => E (e.symm i) (e.symm j) k ^ 2)

theorem multi_multiple {t : ℕ} (h : MultiFeasible D m R d ε)
    (ht : 0 < t) (hdt : d ∣ t) : MultiFeasible D m R t ε := by
  obtain ⟨hd,a,b,c,A,G,E,ha,hg,hE⟩ := h
  obtain ⟨v,rfl⟩ := hdt
  refine ⟨ht,a,b,c,fun i j k => A i j k * v,G,E,?_,hg,hE⟩
  intro i j k
  rw [ha,div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring

theorem multi_class_lift (hL : 0 < L) (hf : MultiFeasible D m R d ε)
    (hr : Nat.gcd d L ∣ r) :
    ∃ t, MultiFeasible D m R t ε ∧ t ≡ r [MOD L] ∧ t ≤ d*L := by
  let k := Nat.chineseRemainder' hr.zero_modEq_nat
  have hkd : d ∣ k.val := Nat.modEq_zero_iff_dvd.mp k.property.1
  have hkl : k.val ≡ r [MOD L] := k.property.2
  by_cases hz : k.val = 0
  · rw [hz] at hkl
    exact ⟨_,multi_multiple hf (Nat.mul_pos hf.1 hL) (dvd_mul_right _ _),
      (dvd_mul_left L d).modEq_zero_nat.trans hkl,le_rfl⟩
  have hle : Nat.lcm d L ≤ d*L := Nat.le_of_dvd (Nat.mul_pos hf.1 hL)
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  exact ⟨_,multi_multiple hf (Nat.pos_of_ne_zero hz) hkd,hkl,
    (Nat.chineseRemainder'_lt_lcm hr.zero_modEq_nat hf.1.ne' hL.ne').le.trans hle⟩

end TongWorld.ArithmeticCuts
