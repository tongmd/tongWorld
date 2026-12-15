import TongWorld.ResidueMaps
import TongWorld.MultiMerge

/-! # An error constant for fixed integral changes of coordinates -/

namespace TongWorld.ArithmeticCuts

variable {I J : Type*} [Fintype I] [Fintype J]

theorem koszul_error_constant (X Y Z : J → I → ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : I → I → I → ℤ) (u : ℝ), 0 ≤ u →
      (∀ i j k, |(F i j k:ℝ)| ≤ u) →
      ∀ x y z, |(modeChange F X Y Z x y z:ℝ)| ≤ C*u := by
  let w (x : J × J × J) := ∑ i, ∑ j, ∑ k,
    |((X x.1 i * Y x.2.1 j * Z x.2.2 k : ℤ):ℝ)|
  obtain ⟨C,hC⟩ := (Set.finite_range w).bddAbove
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun F u hu hF x y z => ?_⟩
  have hw : w (x,y,z) ≤ max 1 C := (hC (Set.mem_range_self _)).trans (le_max_right _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hu)
  simp only [w,modeChange,Int.cast_sum,Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
  rw [Int.cast_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hF i j k) (abs_nonneg _)

omit [Fintype J] in
theorem koszul_mode_residual {d : ℕ} (H A : I → I → I → ℤ) (X Y Z : J → I → ℤ) (i j k : J) :
    modeChange (fun x y z => (d:ℤ)*H x y z-A x y z) X Y Z i j k =
      (d:ℤ)*modeChange H X Y Z i j k - modeChange A X Y Z i j k := by
  simp only [modeChange,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  ring

end TongWorld.ArithmeticCuts
