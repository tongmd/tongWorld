import TongWorld.ResidueProduct
import TongWorld.TableLiftProduct

/-! # Fixed error numerators under direct products of abelian groups -/

namespace TongWorld.ArithmeticCuts

/-- The same integral error numerator works on every positive
denominator congruent to one modulo the correction modulus. -/
def FixedLift (I : Type*) [DecidableEq I] [AddCommGroup I] (m R : ℕ) : Prop :=
  ∃ F : I → I → I → ℤ, ∀ d : ℕ, 0 < d → d ≡ 1 [MOD m] →
    ResidueCP (m*d) R (fun i j k => (d:ℤ)*(if i+j=k then 1 else 0) - F i j k)

/-- Increasing the rank budget preserves the fixed numerator. -/
theorem fixed_lift_promote {I : Type*} [DecidableEq I] [AddCommGroup I]
    {m R S : ℕ} (hle : R ≤ S) (h : FixedLift I m R) : FixedLift I m S := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,fun d hd hmod => residue_pad hle (hF d hd hmod)⟩

private theorem residue_addition_table (K : Type*) [Fintype K] [DecidableEq K]
    [AddCommGroup K] {M : ℕ} (hm : 2 ≤ M) :
    ResidueCP M (Fintype.card K) (fun i j k : K => if i+j=k then 1 else 0) := by
  obtain ⟨a,b,c,U,hU,hu⟩ := addition_table_lift K hm
  let e := (Fintype.equivFin K).symm
  refine ⟨fun l => a (e l),fun l => b (e l),fun l => c (e l),U,fun i j k => ?_,
    fun i j k => (Int.modEq_iff_dvd.mpr (hu i j k)).symm⟩
  exact (e.sum_comp (fun l => a l i * b l j * c l k)).trans (hU i j k)

/-- Tensor the fixed numerator on the first factor with the exact
addition table on the second. The rank cost is a factor of |K|. -/
theorem fixed_lift_factor {G I K : Type*}
    [Fintype G] [DecidableEq G] [AddCommGroup G]
    [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype K] [DecidableEq K] [AddCommGroup K]
    {m R S : ℕ} (hm : 2 ≤ m) (e : G ≃+ I × K)
    (hb : Fintype.card K * R ≤ S) (h : FixedLift I m R) : FixedLift G m S := by
  apply fixed_lift_promote hb
  obtain ⟨F,hF⟩ := h
  let f (i : G) := (e i).1
  let g (i : G) := (e i).2
  have hadd (i j k : G) : i+j=k ↔ f i + f j = f k ∧ g i + g j = g k := by
    rw [← e.injective.eq_iff,map_add,Prod.mk.injEq]
    rfl
  refine ⟨fun i j k => (if g i + g j = g k then 1 else 0) * F (f i) (f j) (f k),
    fun d hd hmod => ?_⟩
  have hm' : 2 ≤ m*d := hm.trans (Nat.le_mul_of_pos_right m hd)
  convert residue_cp_mul (residue_pull (residue_addition_table K hm') g)
    (residue_pull (hF d hd hmod) f) using 1
  funext i j k
  by_cases hg : g i + g j = g k <;> simp [hadd i j k,hg]

end TongWorld.ArithmeticCuts
