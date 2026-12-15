import TongWorld.PrimitiveKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic

/-! # The first variation of a singular slice modulo a prime -/

namespace TongWorld.ArithmeticCuts
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

private theorem kernel_line (u v w : I → ZMod p) {d : ZMod p} (hd : d ≠ 0)
    (hw : ∃ i, w i ≠ 0)
    (h : ∀ i, ∑ j, ((if i=j then d else 0) - u i*v j)*w j = 0) :
    (∑ i, v i*u i) = d ∧ ∃ c : ZMod p, c ≠ 0 ∧ ∀ i, w i = c*u i := by
  let b := ∑ j, v j*w j
  have he (i : I) : d*w i = u i*b := by
    specialize h i
    simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_assoc,← Finset.mul_sum] at h
    exact sub_eq_zero.mp h
  have hb : b ≠ 0 := by
    obtain ⟨i,hi⟩ := hw
    intro h0
    exact (mul_ne_zero hd hi) ((he i).trans (by rw [h0,mul_zero]))
  have hx (i : I) : w i = b/d*u i := by
    rw [div_mul_eq_mul_div,eq_div_iff hd,mul_comm,he,mul_comm]
  have hd' : (∑ i, v i*u i)*b = d*b := by
    conv_rhs => unfold b
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,← he,mul_left_comm]
  exact ⟨mul_right_cancel₀ hb hd',b/d,div_ne_zero hb hd,hx⟩

/-- If F and F+pG are singular and F reduces to dI-uvᵀ with d nonzero,
then vᵀu=d and vᵀGu=0 in the residue field. -/
theorem pencil_residue (F G : Matrix I I ℤ) (u v : I → ZMod p)
    {d : ZMod p} (hd : d ≠ 0)
    (hre : ∀ i j, (F i j : ZMod p) = (if i=j then d else 0) - u i*v j)
    (hf : F.det = 0) (hg : (F + (p:ℤ) • G).det = 0) :
    (∑ i, v i*u i) = d ∧ ∑ i, v i * (∑ j, (G i j : ZMod p)*u j) = 0 := by
  obtain ⟨y,w,hy,hw,hyl,hwr,h⟩ := pencil_kernel (Fact.out : Nat.Prime p).one_lt F G hf hg
  obtain ⟨hvu,b,hb,hwb⟩ := kernel_line u v w hd hw (by simpa only [hre] using hwr)
  obtain ⟨_,a,ha,hya⟩ := kernel_line v u y hd hy (by
    intro i
    simpa only [hre, eq_comm (a := i), mul_comm (v i)] using hyl i)
  refine ⟨hvu,?_⟩
  apply (mul_eq_zero.mp (show (a*b) * (∑ i, v i * (∑ j, (G i j : ZMod p)*u j)) = 0
    from ?_)).resolve_left (mul_ne_zero ha hb)
  rw [← h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hya,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hwb]
  ring

end TongWorld.ArithmeticCuts
