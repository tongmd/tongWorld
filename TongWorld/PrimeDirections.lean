import TongWorld.SliceGrid

/-! # Primitive directions over the prime field for elementary abelian addition -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {p d : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [AddCommGroup I]

/-- A primitive direction with collinear translates is nowhere zero.
The order-p translation lemma then makes it constant in the prime field. -/
private theorem prime_direction (v : I → ℤ)
    (hv : ∃ u : I → ℤ, (∑ i, u i * v i) = 1) (hp : ∀ i : I, p • i = 0)
    (h : ∀ i k l, (v (i+k) : ZMod p)*v l = (v k : ZMod p)*v (i+l)) :
    (∀ i, (v i : ZMod p) = v 0) ∧ (v 0 : ZMod p) ≠ 0 := by
  have hn (k : I) : (v k : ZMod p) ≠ 0 := by
    intro hk
    apply one_ne_zero (α := ZMod p)
    apply primitive_pair_cancel v v hv hv
    intro i j
    simpa only [sub_add_cancel,hk,zero_mul,one_mul] using h (i-k) k j
  have hr (x t : I) : (v (x+t) : ZMod p)*v (x-t) = (v x : ZMod p)^2 := by
    simpa only [add_comm t x,add_sub_cancel,sq] using h t x (x-t)
  refine ⟨fun i => ?_,hn 0⟩
  simpa only [zero_add] using prime_period (fun j => (v j : ZMod p)) hn hr (hp i) 0

variable [DecidableEq I]

/-- For a prime-exponent group the two common relations reduce to
nonzero constants, and every lifted slice preserves the right constant. -/
theorem prime_directions (s : SliceGrid I d)
    (hh : ∀ i j k, (s.H i j k : ZMod p) = if i+j=k then 1 else 0)
    (hp : ∀ i : I, p • i = 0) :
    (∀ i, (s.y i : ZMod p) = s.y 0) ∧ (∀ i, (s.z i : ZMod p) = s.z 0) ∧
      (∀ i j, ((s.H i *ᵥ s.z) j : ZMod p) = s.z 0) ∧
      (s.y 0 : ZMod p) ≠ 0 ∧ (s.z 0 : ZMod p) ≠ 0 := by
  have hl (i k : I) : ((s.y ᵥ* s.H i) k : ZMod p) = s.y (k-i) := by
    simp [vecMul,dotProduct,hh,← eq_sub_iff_add_eq']
  have hr (i k : I) : ((s.H i *ᵥ s.z) k : ZMod p) = s.z (i+k) := by
    simp [mulVec,dotProduct,hh,ite_mul]
  obtain ⟨hy,hy0⟩ := prime_direction s.y s.py hp (by
    intro i k l
    have h := congrArg (Int.cast : ℤ → ZMod p) (s.left_cross (-i) k l)
    simpa only [Int.cast_mul,hl,sub_neg_eq_add,sub_zero,add_comm k i,add_comm l i] using h)
  obtain ⟨hz,hz0⟩ := prime_direction s.z s.pz hp (by
    intro i k l
    have h := congrArg (Int.cast : ℤ → ZMod p) (s.right_cross i k l)
    simpa only [Int.cast_mul,hr,zero_add] using h)
  exact ⟨hy,hz,fun i j => (hr i j).trans (hz (i+j)),hy0,hz0⟩

end TongWorld.ArithmeticCuts
