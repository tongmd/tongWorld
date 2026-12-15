import TongWorld.PencilBridge
import TongWorld.PencilOrder

/-! # Contractions of a split tensor in the truncated polynomial basis -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut

variable {n t : ℕ} {K : Type*} [Field K] {A B : Table n K} {f x : V n K}

def reverse (x : V n K) : V n K := fun i => x i.rev

omit [Field K] in
@[simp] theorem reverse_twice (x : V n K) : reverse (reverse x) = x := by
  funext i
  simp [reverse]

theorem reverse_add (x y : V n K) : reverse (x + y) = reverse x + reverse y := rfl
theorem reverse_sub (x y : V n K) : reverse (x - y) = reverse x - reverse y := rfl

private theorem contraction (h : Splits A B) (hf : f ᵥ* flat A = 0) (j k : Fin n) :
    slice B f j k = ∑ i, if i.val+j.val+k.val+1=n then f i else 0 := by
  have hz : slice A f j k = 0 := congrFun hf (j,k)
  rw [← zero_add (slice B f j k)]
  conv => lhs; rw [← hz]
  unfold Splits at h
  simp only [slice,of_apply,← Finset.sum_add_distrib,← mul_add,h,mul_ite,mul_one,mul_zero]

theorem mul_right (h : Splits A B) (hf : f ᵥ* flat A = 0) (x : V n K) :
    slice B f *ᵥ x = reverse (prod f x) := by
  funext j
  simp only [mulVec,dotProduct,contraction h hf,Finset.sum_mul,ite_mul,zero_mul,
    reverse,prod_apply,Fin.val_rev]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  exact if_congr (by omega) rfl rfl

theorem mul_left (h : Splits A B) (hf : f ᵥ* flat A = 0) (x : V n K) :
    x ᵥ* slice B f = reverse (prod f x) := by
  funext k
  simp only [vecMul,dotProduct,contraction h hf,Finset.mul_sum,mul_ite,mul_zero,
    reverse,prod_apply,Fin.val_rev]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact if_congr (by omega) (mul_comm _ _) rfl

theorem ker_slice (h : Splits A B) (hf : f ᵥ* flat A = 0) (ht : AtOrder f t) :
    LinearMap.ker (slice B f).mulVecLin = tail n K (n-t) := by
  rw [← prod_kernel ht]
  ext y
  change slice B f *ᵥ y = 0 ↔ prod f y = 0
  rw [mul_right h hf]
  exact ⟨fun he => by rw [← reverse_twice (prod f y), he]; rfl, fun he => by rw [he]; rfl⟩

variable [NeZero n]

private theorem slice_zero (B : Table n K) (j k : Fin n) :
    slice B (Pi.single 0 1) j k = B 0 j k := by
  simp [slice,Pi.single_apply,ite_mul]

private theorem contraction_zero (h : Splits A B) (hx : x ᵥ* flat A = 0)
    (j k : Fin n) (hz : j = 0 ∨ k = 0) : slice B x j k = x (j+k).rev := by
  rw [contraction h hx, Finset.sum_eq_single_of_mem (j+k).rev (Finset.mem_univ _)]
  · apply if_pos
    rcases hz with rfl|rfl <;> simp only [Fin.val_zero,zero_add,add_zero,Fin.val_rev] <;> omega
  intro i _ hi
  apply if_neg
  intro he
  apply hi
  ext
  rcases hz with rfl|rfl <;> simp only [zero_add,add_zero,Fin.val_rev] <;>
    simp only [Fin.val_zero] at he <;> omega

theorem unit_left (h : Splits A B) (hx : x ᵥ* flat (turn A) = 0) :
    x ᵥ* slice B (Pi.single 0 1) = reverse x := by
  funext k
  simp only [vecMul,dotProduct,slice_zero]
  simpa only [add_zero] using contraction_zero h.turn hx k 0 (Or.inr rfl)

theorem unit_right (h : Splits A B) (hx : x ᵥ* flat (turn (turn A)) = 0) :
    slice B (Pi.single 0 1) *ᵥ x = reverse x := by
  funext j
  simp only [mulVec,dotProduct,slice_zero]
  rw [show (∑ k, B 0 j k * x k) = slice (turn (turn B)) x 0 j from
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _),contraction_zero h.turn.turn hx _ _ (Or.inl rfl),
    zero_add]
  rfl

end TongWorld.ArithmeticCuts.Pencil
