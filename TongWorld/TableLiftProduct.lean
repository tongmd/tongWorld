import TongWorld.RealTableLift
import TongWorld.CyclicCoordinates
import TongWorld.TwistedProduct
import TongWorld.TwistedCycle
import TongWorld.MultiMerge

/-! # Real lifts of addition tables under products and reindexing -/

namespace TongWorld.ArithmeticCuts

/-- An additive equivalence transports the three coordinates and
the summand index of a lift. -/
theorem table_lift_reindex {I K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype K] [DecidableEq K] [AddCommGroup K] {m : ℕ}
    (e : I ≃+ K) (h : RealTableLift K m) : RealTableLift I m := by
  obtain ⟨a,b,c,U,hr,hu⟩ := h
  refine ⟨fun l i => a (e l) (e i),fun l j => b (e l) (e j),fun l k => c (e l) (e k),
    fun i j k => U (e i) (e j) (e k),fun i j k => ?_,fun i j k => ?_⟩
  · exact (e.toEquiv.sum_comp (fun l => a l (e i) * b l (e j) * c l (e k))).trans
      (hr (e i) (e j) (e k))
  · simpa only [← map_add,e.injective.eq_iff] using hu (e i) (e j) (e k)

/-- Multiplying the coordinate lifts gives one real summand per element
of the product group, including for the empty product. -/
theorem table_lift_pi {J : Type*} [Fintype J] [DecidableEq J] (G : J → Type*)
    [∀ t, Fintype (G t)] [∀ t, DecidableEq (G t)] [∀ t, AddCommGroup (G t)]
    {m : ℕ} (h : ∀ t, RealTableLift (G t) m) : RealTableLift (∀ t, G t) m := by
  simpa only [Finset.prod_const_one] using
    twisted_product G (m := m) (fun _ _ _ => 1) h

/-- Finite abelian groups inherit real lifts from cyclic groups. -/
theorem table_lift_product (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m : ℕ} (hc : ∀ (n : ℕ) [NeZero n], RealTableLift (ZMod n) m) : RealTableLift I m := by
  obtain ⟨k,n,hn,⟨e⟩⟩ := cyclic_equiv I
  letI (i : Fin k) : NeZero (n i) := ⟨(hn i).ne'⟩
  exact table_lift_reindex e (table_lift_pi (fun i => ZMod (n i)) (fun i => hc (n i)))

theorem addition_table_lift (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m : ℕ} (hm : 2 ≤ m) : RealTableLift I m := by
  refine table_lift_product I (fun n _ => ?_)
  simpa only [ite_self] using (twisted_cycle (n := n) hm 1)

/-- With no real error, a denominator of one attains the dimension bound. -/
theorem multi_exact_upper (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m : ℕ} (hm : 2 ≤ m) :
    MultiFeasible (fun i j : I => i+j) m (Fintype.card I) 1 0 := by
  obtain ⟨a,b,c,U,hU,hdef⟩ := addition_table_lift I hm
  choose g hg using hdef
  let e := (Fintype.equivFin I).symm
  have h (i j k : I) := (e.sum_comp (fun l => a l i * b l j * c l k)).trans (hU i j k)
  refine ⟨by decide,fun l => a (e l),fun l => b (e l),fun l => c (e l),U,
    fun i j k => -g i j k,fun _ _ _ => 0,fun i j k => ?_,fun i j k => ?_,by simp⟩
  · simpa only [Nat.cast_one,div_one] using h i j k
  · rw [h]
    have eq := congrArg (Int.cast : ℤ → ℝ) (hg i j k)
    simp only [Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_mul,
      Int.cast_natCast] at eq
    simp only [Int.cast_neg,mul_neg,add_zero,← sub_eq_add_neg]
    rw [← eq,sub_sub_cancel]

end TongWorld.ArithmeticCuts
