import TongWorld.PencilResidue
import Mathlib.Tactic.Abel

/-! # A multiplicative recurrence forced by singular pencils of group slices -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime]

def slicePair (b c : I → ZMod p) (x : I) := ∑ i, c (-(x+i))*b i

omit [DecidableEq I] [Fact p.Prime] in
private theorem shift_pair (b c : I → ZMod p) (x t : I) :
    (∑ i, c (-(x+i))*b (i+t)) = slicePair b c (x-t) := by
  unfold slicePair
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun i => c (-(x-t+i))*b i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp
  rw [show x-t+(i+t)=x+i by abel]

/-- The reduction of one slice detects the scalar product. Perturbing
by p times a translated slice also detects its first variation. -/
theorem shift_pencil (F G : Matrix I I ℤ) (a b c : I → ZMod p) (x t : I)
    {d : ZMod p} (hd : d ≠ 0)
    (hf : ∀ i j, (F i j : ZMod p) = (if i=j then d else 0) - a x*b i*c (-(x+j)))
    (hg : ∀ i j, (G i j : ZMod p) = (if i+t=j then d else 0) - a (x+t)*b i*c (-(x+j)))
    (hF : F.det = 0) (hG : (F + (p:ℤ) • G).det = 0) :
    a x * slicePair b c x = d ∧ a x * slicePair b c (x-t) = a (x+t) * slicePair b c x := by
  let u := fun i => a x * b i
  let v := fun i => c (-(x+i))
  obtain ⟨hvu,h⟩ := pencil_residue F G u v hd hf hF hG
  have hrow (i : I) : (∑ j, (G i j : ZMod p)*u j) = d*u (i+t) - a (x+t)*b i*d := by
    simp only [hg, sub_mul, Finset.sum_sub_distrib,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← hvu]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  constructor
  · rw [← hvu,slicePair,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  apply mul_left_cancel₀ hd
  apply sub_eq_zero.mp
  rw [← shift_pair,slicePair,← h]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,hrow]
  unfold v u
  ring

omit [DecidableEq I] in
/-- Adjacent ratios are constant along each arithmetic progression. -/
theorem slice_recurrence (a b c : I → ZMod p) {d : ZMod p} (hd : d ≠ 0)
    (h : ∀ x t, a x * slicePair b c x = d ∧
      a x * slicePair b c (x-t) = a (x+t) * slicePair b c x) :
    (∀ x, a x ≠ 0) ∧ (∀ x t, a (x+t) * a (x-t) = a x ^ 2) ∧
      (∑ i, b i * c (-i)) ≠ 0 := by
  have h0 (x : I) := (h x 0).1
  have hne (x : I) : a x * slicePair b c x ≠ 0 := (h0 x).trans_ne hd
  refine ⟨fun x => left_ne_zero_of_mul (hne x),?_,?_⟩
  · intro x t
    apply mul_right_cancel₀ hd
    calc
      _ = a (x-t) * a x * (a (x+t) * slicePair b c x) := by rw [← h0 x]; ring
      _ = a x^2 * (a (x-t) * slicePair b c (x-t)) := by rw [← (h x t).2]; ring
      _ = _ := by rw [h0]
  · simpa only [slicePair,zero_add,mul_comm] using right_ne_zero_of_mul (hne 0)

end TongWorld.ArithmeticCuts
