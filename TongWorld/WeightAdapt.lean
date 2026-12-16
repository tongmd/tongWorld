import TongWorld.WeightRule

/-! # Normalized leading coefficients at marked coordinates -/

namespace TongWorld.ArithmeticCuts.TriCut
open Finset

variable {n : ℕ} {K : Type*} [Field K] {A B : Table n K}

private def Adapt (A : Table n K) (i : Fin n) (x : Fin n → K) : Prop :=
  x i = 1 ∧ (∀ a : Fin n, a < i → x a = 0) ∧
    (orders A i → ∀ j k, ∑ a, x a * A a j k = 0)

private theorem adapt (A : Table n K) : ∃ U : Rows n K, ∀ i, Adapt A i (U i) := by
  suffices h : ∀ i, ∃ x, Adapt A i x by
    choose U hU using h
    exact ⟨U,hU⟩
  intro i
  by_cases ho : orders A i
  · obtain ⟨x,hx,hi,hz⟩ := ho
    refine ⟨fun a => (x i)⁻¹ * x a,inv_mul_cancel₀ hi,fun a ha => ?_,fun _ j k => ?_⟩
    · simp only [hz _ ha,mul_zero]
    · have he : ∑ a, x a * A a j k = 0 := congrFun hx (j,k)
      simp only [mul_assoc,←mul_sum,he,mul_zero]
  exact ⟨fun a => if a=i then 1 else 0,if_pos rfl,fun a ha => if_neg (ne_of_lt ha),
    fun h => (ho h).elim⟩

private theorem lead_value {i j k : Fin n} {x y z : Fin n → K}
    (h : Splits A B) (hx : Adapt A i x) (hy : Adapt (turn A) j y)
    (hz : Adapt (turn (turn A)) k z)
    (hm : orders A i ∨ orders (turn A) j ∨ orders (turn (turn A)) k)
    (hn : n ≤ i.val+j.val+k.val+1) :
    axesValue B x y z = if i.val+j.val+k.val+1=n then 1 else 0 := by
  have hv : axesValue A x y z = 0 := by
    rcases hm with hi|hj|hk
    · exact axes_kill_first (hx.2.2 hi)
    · exact axes_kill_second (hy.2.2 hj)
    · exact axes_kill_third (hz.2.2 hk)
  let f := fun a b c : Fin n => x a*y b*z c *
    (if a.val+b.val+c.val+1=n then 1 else 0)
  have hs : axesValue B x y z = ∑ a, ∑ b, ∑ c, f a b c := by
    unfold Splits at h
    simp only [f,← h,mul_add,sum_add_distrib]
    unfold axesValue at *
    rw [hv,zero_add]
  have support (a b c : Fin n) (he : f a b c ≠ 0) : a=i ∧ b=j ∧ c=k := by
    have ha : i ≤ a := le_of_not_gt fun hlt => he (by simp [f,hx.2.1 _ hlt])
    have hb : j ≤ b := le_of_not_gt fun hlt => he (by simp [f,hy.2.1 _ hlt])
    have hc : k ≤ c := le_of_not_gt fun hlt => he (by simp [f,hz.2.1 _ hlt])
    have htt : a.val+b.val+c.val+1=n := by
      by_cases hne : a.val+b.val+c.val+1=n
      · exact hne
      exact (he (by simp [f,hne])).elim
    omega
  rw [hs,sum_eq_single_of_mem i (mem_univ _),sum_eq_single_of_mem j (mem_univ _),
    sum_eq_single_of_mem k (mem_univ _)]
  · simp [f,hx.1,hy.1,hz.1]
  · exact fun c _ hc => Classical.byContradiction fun he => hc (support _ _ _ he).2.2
  · exact fun b _ hb => sum_eq_zero fun c _ =>
      Classical.byContradiction fun he => hb (support _ _ _ he).2.1
  · exact fun a _ ha => sum_eq_zero fun b _ => sum_eq_zero fun c _ =>
      Classical.byContradiction fun he => ha (support _ _ _ he).1

theorem weight_adapt {m : ℕ × ℕ × ℕ} {a b c : Fin n → ℕ} {d : ℕ}
    (h : Splits A B) (hu : Uses m (orders A) (orders (turn A)) (orders (turn (turn A))))
    (hok : DropOK m a b c d) :
    ∃ U V W : Rows n K, ∀ i j k : Fin n, a i+b j+c k ≤ d →
      mix B U V W i j k = if i.val+j.val+k.val+1=n then 1 else 0 := by
  obtain ⟨U,hU⟩ := adapt A
  obtain ⟨V,hV⟩ := adapt (turn A)
  obtain ⟨W,hW⟩ := adapt (turn (turn A))
  refine ⟨U,V,W,fun i j k hle => ?_⟩
  obtain ⟨hm,hn,_⟩ := hok i j k hle
  exact lead_value h (hU i) (hV j) (hW k)
    (hm.imp (hu.1 _) (fun e => e.imp (hu.2.1 _) (hu.2.2 _))) hn

end TongWorld.ArithmeticCuts.TriCut
