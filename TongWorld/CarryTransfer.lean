import TongWorld.MultiMerge
import TongWorld.RecordLift
import TongWorld.TwistedTable

/-! # Transfer across an addition law with carries -/

namespace TongWorld.ArithmeticCuts

/-- Changing the numerator by a multiple of md can be absorbed into
the integral correction without changing the error. -/
private theorem carry_adjust {m d : ℕ} (hd : 0 < d) {u v : ℤ} (g : ℤ)
    (h : u ≡ v [ZMOD (m:ℤ)*d]) {E T : ℝ} (he : (v:ℝ)/d + (m:ℝ)*g + E = T) :
    ∃ G : ℤ, (u:ℝ)/d + (m:ℝ)*G + E = T := by
  obtain ⟨q,hq⟩ := h.dvd
  have hh : (v:ℝ) - u = (m:ℝ)*d*q := by exact_mod_cast hq
  have hv : (v:ℝ)/d = (u:ℝ)/d + (m:ℝ)*q := by
    rw [← sub_eq_iff_eq_add',← sub_div,hh,mul_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨g+q,?_⟩
  rw [← he,hv,Int.cast_add]
  ring

variable {I K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype K] [DecidableEq K] [AddCommGroup K]

omit [DecidableEq K] in
/-- Each low pair has exactly one low output, and its carry translates
the first high input bijectively. -/
private theorem carry_energy (p : I → I → K) (E : K → K → K → ℝ) :
    (∑ x : I × K, ∑ y : I × K, ∑ z : I × K,
      (if x.1+y.1=z.1 then E (x.2+p x.1 y.1) y.2 z.2 else 0)^2) =
    (Fintype.card I:ℝ)^2 * (∑ i, ∑ j, ∑ k, E i j k ^ 2) := by
  have hz (x y : I) (i j : K) :
      (∑ z : I, ∑ k, (if x+y=z then E (i+p x y) j k else 0)^2) =
      ∑ k, E (i+p x y) j k ^ 2 := by
    rw [Finset.sum_eq_single (x+y)]
    · simp
    · intro z _ h
      simp [Ne.symm h]
    · simp
  have hs (x y : I) :
      (∑ i, ∑ j, ∑ k, E (i+p x y) j k ^ 2) = ∑ i, ∑ j, ∑ k, E i j k ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (p x y)) (fun i => ∑ j, ∑ k, E i j k ^ 2)
  have hx (x : I) :
      (∑ i, ∑ y, ∑ j, ∑ k, E (i+p x y) j k ^ 2) =
        (Fintype.card I:ℝ) * (∑ i, ∑ j, ∑ k, E i j k ^ 2) := by
    rw [Finset.sum_comm]
    simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Fintype.sum_prod_type,hz,hx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

/-- A weighted lift for the low digit compensates for translation of the
high digit. The rank budget is the number of low digits. -/
theorem carry_transfer {m d : ℕ} {ε : ℝ} (p : I → I → K)
    (ht : ∃ (a b c : K → ℝ) (A G : K → K → K → ℤ) (E : K → K → K → ℝ),
      (∀ i j k, a i * b j * c k = (A i j k:ℝ)/d) ∧
      (∀ i j k, a i * b j * c k + (m:ℝ)*G i j k + E i j k =
        if i+j = k then 1 else 0) ∧
      (∃ s : I → I → ℤ, TwistedTable I (m*d) s ∧ ∀ x y i j k,
        A (i+p x y) j k ≡ s x y * A i j k [ZMOD (m:ℤ)*d]) ∧
      (∑ i, ∑ j, ∑ k, E i j k ^ 2) ≤ ε^2 * (Fintype.card K:ℝ)^2)
    (hd : 0 < d) :
    MultiFeasible (fun x y : I × K => (x.1+y.1, x.2+y.2+p x.1 y.1)) m (Fintype.card I) d ε := by
  obtain ⟨a,b,c,A,G,E,ha,hg,⟨s,⟨u,v,w,U,hu,hw⟩,hs⟩,he⟩ := ht
  let B (x y z : I × K) := U x.1 y.1 z.1 * A x.2 y.2 z.2
  let F (x y z : I × K) := if x.1+y.1=z.1 then E (x.2+p x.1 y.1) y.2 z.2 else 0
  have hc (x y z : I × K) : ∃ g : ℤ,
      (B x y z:ℝ)/d + (m:ℝ)*g + F x y z =
        if (x.1+y.1,x.2+y.2+p x.1 y.1) = z then 1 else 0 := by
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    obtain ⟨z,k⟩ := z
    have hU : U x y z ≡ (if x+y=z then s x y else 0) [ZMOD (m:ℤ)*d] :=
      (Int.modEq_iff_dvd.mpr (by simpa only [Nat.cast_mul] using hw x y z)).symm
    simp only [B,F,Prod.mk.injEq]
    by_cases h : x+y=z
    · rw [if_pos h] at hU
      apply carry_adjust hd (G (i+p x y) j k)
        ((hU.mul_right (A i j k)).trans (hs x y i j k).symm)
      simpa only [ha,h,if_true,true_and,add_right_comm i (p x y) j] using hg (i+p x y) j k
    · rw [if_neg h] at hU
      have hzero := hU.mul_right (A i j k)
      rw [zero_mul] at hzero
      apply carry_adjust hd 0 hzero
      simp [h]
  choose H hH using hc
  let e := (Fintype.equivFin I).symm
  let a' (l : Fin (Fintype.card I)) (x : I × K) := u (e l) x.1 * a x.2
  let b' (l : Fin (Fintype.card I)) (x : I × K) := v (e l) x.1 * b x.2
  let c' (l : Fin (Fintype.card I)) (x : I × K) := w (e l) x.1 * c x.2
  have hB (x y z : I × K) :
      (∑ l, a' l x * b' l y * c' l z) = (B x y z:ℝ)/d := by
    have hterm (l) : a' l x * b' l y * c' l z =
        u (e l) x.1 * v (e l) y.1 * w (e l) z.1 * (a x.2 * b y.2 * c z.2) := by
      unfold a' b' c'
      ring
    simp only [hterm,← Finset.sum_mul]
    rw [e.sum_comp (fun l => u l x.1 * v l y.1 * w l z.1),hu,ha,← mul_div_assoc]
    exact congrArg (fun r : ℝ => r / d) (Int.cast_mul _ _).symm
  refine ⟨hd,a',b',c',B,H,F,hB,fun x y z => ?_,?_⟩
  · rw [hB]
    exact hH x y z
  · unfold F
    rw [carry_energy,Fintype.card_prod,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg (Fintype.card I:ℝ))).trans_eq ?_
    ring

end TongWorld.ArithmeticCuts
