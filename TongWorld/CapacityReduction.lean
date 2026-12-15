import TongWorld.CapacityTest
import TongWorld.RowReplacement
import TongWorld.CleanCapacity
import TongWorld.FamilyAverage
import TongWorld.FamilyClean

/-! # Exact arithmetic reduction by averaging or by finding a diagonal block -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {R m d : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j)) (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hm : 2 ≤ m) (hd : 0 < d) (hk : d^2 ≤ Fintype.card J ∨ (d:ℝ)^2*(ε^2*Fintype.card I) < Fintype.card J)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R)

include hc hi hm hd hk hz in
/-- One block allows every row containing an off-diagonal error to be
replaced by a zero numerator. The global energy pays for all replacements. -/
theorem capacity_necessary (hf : TensorFeasible (supportTensor e) P m d ε) :
    CapacityTest I R m d ε := by
  obtain ⟨_,B,G,Z,E,hP,ha,h,hE⟩ := hf
  rw [support_energy] at hE
  let F (x : Entries A) := (d:ℤ)*((if x ∈ Set.range e then 1 else 0) - (m:ℤ)*G x) - B x
  have grid (x : Entries A) : (F x:ℝ) = (d:ℝ)*E x := by
    have he : E x = supportTensor e x - (m:ℝ)*G x - (B x:ℝ)/d := by
      rw [← ha]
      linarith only [h x]
    rw [he]
    simp only [F,supportTensor,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      apply_ite Int.cast,Int.cast_one,Int.cast_zero]
    field_simp
    ring
  have hF (x : Entries A) : Z x + (m:ℝ)*G x + (F x:ℝ)/d = supportTensor e x := by
    rw [grid,mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
    exact h x
  have bound : (∑ x, (F x:ℝ)^2) ≤ (d:ℝ)^2*(ε^2*Fintype.card I) := by
    simp only [grid,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hE (sq_nonneg _)
  obtain ⟨a,havg⟩ := hk.elim (fun h₁ => family_average e C hc hi hd h₁ F)
    (fun h₂ => family_clean e C hc hi d F (bound.trans_lt h₂))
  let M := spliceMatrix e (C a) F
  refine ⟨rowCoefficient d M,row_coefficient_bound d M,?_,?_⟩
  · intro b hb hdiv
    refine (Finset.card_le_card (row_coefficient_support d b M)).trans ?_
    exact clean_rows_capacity hm hd hb hdiv M (spliceMatrix e (C a) G) (spliceMatrix e (C a) Z)
      ((splice_rank e (C a) Z).trans (hz Z hP a))
      (fun i j => (hF _).trans (splice_support e (C a) (hc a) i j))
  · have hdiag (i : I) : M i i = F (e i) := by simp only [M,spliceMatrix,Matrix.of_apply,splice_self]
    have hrow := row_replacement d M
    simp only [hdiag] at hrow
    exact (hrow.trans havg).trans bound

include hc hi hm hd hk hp hz in
/-- In this range a single finite test decides feasibility for CP rank,
all flattenings and every intermediate constraint enforcing these cuts. -/
theorem capacity_iff (hr : R ≤ Fintype.card I) :
    TensorFeasible (supportTensor e) P m d ε ↔ CapacityTest I R m d ε := by
  refine ⟨capacity_necessary e C hc hi hm hd hk P hz,?_⟩
  rintro ⟨c,_,hcap,herr⟩
  obtain ⟨hd',B,G,Z,E,hZ,ha,h,hE⟩ := clean_upper e hr hm hd c hcap herr
  exact ⟨hd',B,G,Z,E,hp Z hZ,ha,h,hE⟩

end TongWorld.ArithmeticCuts
