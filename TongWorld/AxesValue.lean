import TongWorld.AxesMissing

/-! # Top coefficient evaluations on kernel vectors -/

namespace TongWorld.ArithmeticCuts
open Finset
variable {n a b c : ℕ} {K : Type*} [Field K]
variable {A B : Fin n → Fin n → Fin n → K} {x y z : Fin n → K}

def axesValue (A : Fin n → Fin n → Fin n → K) (x y z : Fin n → K) : K :=
  ∑ i, ∑ j, ∑ k, x i * y j * z k * A i j k

theorem axes_kill_first (h : ∀ j k, ∑ i, x i * A i j k = 0) : axesValue A x y z = 0 := by
  unfold axesValue
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have he (i) : x i * y j * z k * A i j k = y j * z k * (x i * A i j k) := by ac_rfl
  simp only [he,← mul_sum,h,mul_zero]

theorem axes_kill_second (h : ∀ k i, ∑ j, y j * A i j k = 0) : axesValue A x y z = 0 := by
  unfold axesValue
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have he (j) : x i * y j * z k * A i j k = x i * z k * (y j * A i j k) := by ac_rfl
  simp only [he,← mul_sum,h,mul_zero]

theorem axes_kill_third (h : ∀ i j, ∑ k, z k * A i j k = 0) : axesValue A x y z = 0 := by
  unfold axesValue
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  simp only [mul_assoc,← mul_sum,h,mul_zero]

/-- The top coefficient with a vanishing summand is read from the
leading coordinates whenever their valuations reach the last index. -/
theorem axes_value_lead
    (he : ∀ i j k, A i j k + B i j k = if i.val+j.val+k.val=n-1 then 1 else 0)
    (hA : axesValue A x y z = 0)
    (hx : AxesLead x a) (hy : AxesLead y b) (hz : AxesLead z c) :
    (a+b+c+1=n → axesValue B x y z ≠ 0) ∧ (n ≤ a+b+c → axesValue B x y z = 0) := by
  obtain ⟨⟨u,rfl,hu⟩,hx'⟩ := hx
  obtain ⟨⟨v,rfl,hv⟩,hy'⟩ := hy
  obtain ⟨⟨w,rfl,hw⟩,hz'⟩ := hz
  let f := fun i j k : Fin n => x i * y j * z k *
    (if i.val+j.val+k.val=n-1 then 1 else 0)
  have hsum : axesValue B x y z = ∑ i, ∑ j, ∑ k, f i j k := by
    simp only [f,← he,mul_add,sum_add_distrib]
    unfold axesValue at *
    rw [hA,zero_add]
  have support (i j k) (h : f i j k ≠ 0) :
      u.val ≤ i.val ∧ v.val ≤ j.val ∧ w.val ≤ k.val ∧ i.val+j.val+k.val=n-1 := by
    refine ⟨le_of_not_gt (fun hi => h ?_),le_of_not_gt (fun hj => h ?_),
      le_of_not_gt (fun hk => h ?_),?_⟩
    · simp only [f,hx' i hi,zero_mul]
    · simp only [f,hy' j hj,mul_zero,zero_mul]
    · simp only [f,hz' k hk,mul_zero,zero_mul]
    · by_contra hne
      exact h (by simp only [f,if_neg hne,mul_zero])
  rw [hsum]
  constructor
  · intro hp
    rw [sum_eq_single_of_mem u (mem_univ _),sum_eq_single_of_mem v (mem_univ _),
      sum_eq_single_of_mem w (mem_univ _)]
    · simp only [f,if_pos (show u.val+v.val+w.val=n-1 by omega),mul_one]
      exact mul_ne_zero (mul_ne_zero hu hv) hw
    · intro k _ hk
      by_contra h
      have := support u v k h
      omega
    · intro j _ hj
      refine sum_eq_zero fun k _ => ?_
      by_contra h
      have := support u j k h
      omega
    · intro i _ hi
      refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
      by_contra h
      have := support i j k h
      omega
  · intro hp
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    by_contra h
    have := support i j k h
    omega

end TongWorld.ArithmeticCuts
