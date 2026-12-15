import TongWorld.FixedCyclicLower
import TongWorld.IntegralOuter
import Mathlib.Tactic.LinearCombination

/-! # Sharp lower bound for the binary addition tensor -/

namespace TongWorld.ArithmeticCuts

abbrev BinaryEntry := Fin 2 × Fin 2 × Fin 2

variable {m d : ℕ} {ε : ℝ}

/-- Clear the denominator and factor the integral numerator. -/
theorem binary_residual (hf : CyclicFeasible 2 m d ε) :
    ∃ (F G : BinaryEntry → ℤ) (a b c : Fin 2 → ℤ),
      ((∑ x, F x ^ 2 : ℤ) : ℝ) ≤ 4*(d:ℝ)^2*ε^2 ∧
      ∀ i j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G (i,j,k)) - F (i,j,k)
        = a i*b j*c k := by
  obtain ⟨hd,u,v,w,A,H,E,ha,h,hE⟩ := hf
  obtain ⟨a,b,c,hA⟩ := integral_outer A (fun i => (d:ℝ)*u i) v w (by
    intro i j k
    rw [mul_assoc, mul_assoc, ← mul_assoc (u i), ha, mul_div_cancel₀ _ (by positivity)])
  let G : BinaryEntry → ℤ := fun x => H x.1 x.2.1 x.2.2
  let F : BinaryEntry → ℤ := fun x =>
    (d:ℤ)*((if x.1+x.2.1=x.2.2 then 1 else 0) - (m:ℤ)*G x) - A x.1 x.2.1 x.2.2
  have hF (i j k : Fin 2) : (F (i,j,k):ℝ) = (d:ℝ)*E i j k := by
    have hu : (d:ℝ)*(u i*v j*w k) = (A i j k:ℝ) := by
      rw [ha,mul_div_cancel₀ _ (by positivity)]
    have he := h i j k
    simp only [F,G,Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
      Int.cast_zero, cyclicDecoder] at he ⊢
    linear_combination hu - (d:ℝ)*he
  refine ⟨F,G,a,b,c,?_,fun i j k => ?_⟩
  · simp only [Fintype.sum_prod_type, Int.cast_sum, Int.cast_pow, hF, mul_pow, ← Finset.mul_sum]
    norm_num only [Nat.cast_ofNat] at hE
    convert mul_le_mul_of_nonneg_left hE (sq_nonneg (d:ℝ)) using 1
    ring
  · simp only [F,sub_sub_cancel,hA]

private theorem binary_slice_nonzero (hm : 2 ≤ m) (hd : 0 < d) (i : Fin 2)
    (G : Fin 2 → Fin 2 → ℤ) (a : ℤ) (b c : Fin 2 → ℤ)
    (h : ∀ j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G j k) = a*b j*c k) :
    False := by
  let U (j k : Fin 2) : ℤ := (if i+j=k then 1 else 0) - (m:ℤ)*G j k
  have hdet : U 0 (i+0)*U 1 (i+1) = U 0 (i+1)*U 1 (i+0) := by
    apply mul_left_cancel₀ (show (d:ℤ)*(d:ℤ) ≠ 0 by positivity)
    have hU (j k) : (d:ℤ)*U j k = a*b j*c k := h _ _
    calc
      _ = ((d:ℤ)*U 0 (i+0))*((d:ℤ)*U 1 (i+1)) := by ring
      _ = ((d:ℤ)*U 0 (i+1))*((d:ℤ)*U 1 (i+0)) := by rw [hU,hU,hU,hU]; ring
      _ = _ := by ring
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp only [U, if_true, add_right_inj, hn, hn.symm, if_false] at hdet
  have hdiv : (m:ℤ) ∣ 1 := by
    refine ⟨G 0 (i+0)+G 1 (i+1)-(m:ℤ)*G 0 (i+0)*G 1 (i+1)
      +(m:ℤ)*G 0 (i+1)*G 1 (i+0),?_⟩
    linear_combination hdet
  have hle := Int.le_of_dvd (by decide : (0:ℤ)<1) hdiv
  omega

/-- A missing row of any flattening would give an integral rank-one
matrix congruent to a permutation matrix modulo the modulus. -/
theorem binary_projections (hm : 2 ≤ m) (hd : 0 < d)
    (F G : BinaryEntry → ℤ) (a b c : Fin 2 → ℤ)
    (h : ∀ i j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G (i,j,k)) - F (i,j,k)
        = a i*b j*c k) :
    (∀ i, ∃ j k, F (i,j,k) ≠ 0) ∧ (∀ j, ∃ i k, F (i,j,k) ≠ 0) ∧
    (∀ k, ∃ i j, F (i,j,k) ≠ 0) := by
  refine ⟨fun i => ?_,fun j => ?_,fun k => ?_⟩
  · by_contra! hz
    apply binary_slice_nonzero hm hd i (fun j k => G (i,j,k)) (a i) b c
    intro j k
    simpa only [hz,sub_zero] using h i j k
  · by_contra! hz
    apply binary_slice_nonzero hm hd j (fun i k => G (i,j,k)) (b j) a c
    intro i k
    simpa only [hz,sub_zero,add_comm i j,mul_comm (a i) (b j)] using h i j k
  · by_contra! hz
    apply binary_slice_nonzero hm hd k (fun i j => G (i,j,k)) (c k) a b
    intro i j
    have he : ∀ i j k : Fin 2, i+j=k ↔ k+i=j := by decide
    simpa only [hz,sub_zero,he i j k,mul_comm (a i*b j) (c k),← mul_assoc] using h i j k

private theorem binary_join (hd : 6 ≤ d) (F U : BinaryEntry → ℤ)
    (hs : (∑ x, F x^2) < 11) (x y z w : BinaryEntry)
    (hxy : x=y → x=z) (hx : F x ≠ 0) (hy : F y ≠ 0)
    (h : ((d:ℤ)*U x-F x)*((d:ℤ)*U y-F y) =
      ((d:ℤ)*U z-F z)*((d:ℤ)*U w-F w)) : F z ≠ 0 := by
  intro hz
  have hne : x ≠ y := fun he => hx ((congrArg F (hxy he)).trans hz)
  rw [hz] at h
  have hdiv : (d:ℤ) ∣ F x*F y := by
    refine ⟨U x*F y+F x*U y-U z*F w+(d:ℤ)*(U z*U w-U x*U y),?_⟩
    linear_combination h
  have hle := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hx hy)) ((dvd_abs _ _).mpr hdiv)
  have hpair : F x^2+F y^2 < 11 := by
    have hb := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({x,y} : Finset BinaryEntry))
      (f := fun p => F p ^ 2) (fun i _ _ => sq_nonneg _)
    simpa only [Finset.sum_pair hne] using hb.trans_lt hs
  have ha : |F x*F y| < 6 := by
    apply abs_lt.mpr
    constructor <;> nlinarith only [hpair,sq_nonneg (F x+F y),sq_nonneg (F x-F y)]
  omega

/-- Below eleven units of squared residual, no position can be zero.
Two applications of a flattening minor combine the three projections. -/
theorem binary_full_support (hm : 2 ≤ m) (hd : 6 ≤ d)
    (F G : BinaryEntry → ℤ) (a b c : Fin 2 → ℤ)
    (h : ∀ i j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G (i,j,k)) - F (i,j,k)
        = a i*b j*c k) (hs : (∑ x, F x^2) < 11) :
    ∀ x, F x ≠ 0 := by
  obtain ⟨hi,hj,hk⟩ := binary_projections hm (d := d) (by omega) F G a b c h
  let U : BinaryEntry → ℤ := fun x =>
    (if x.1+x.2.1=x.2.2 then 1 else 0) - (m:ℤ)*G x
  rintro ⟨i,j,k⟩
  obtain ⟨p,q,h₁⟩ := hi i
  obtain ⟨r,s,h₂⟩ := hj j
  obtain ⟨t,v,h₃⟩ := hk k
  have h₄ : F (i,j,s) ≠ 0 := by
    apply binary_join hd F U hs (i,p,q) (r,j,s) _ (r,p,q) _ h₁ h₂
    · simp only [U,h]
      ring
    · simp only [Prod.mk.injEq]
      tauto
  apply binary_join hd F U hs (i,j,s) (t,v,k) _ (t,v,s) _ h₄ h₃
  · simp only [U,h]
    ring
  · simp only [Prod.mk.injEq]
    tauto

theorem binary_denominator_six (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1/12)
    (hf : CyclicFeasible 2 m d ε) : 6 ≤ d := by
  have h := fixed_cyclic_lower_const (N := 2) (by decide) hm he (by linarith) hf
  norm_num at h
  have hl := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d)
  exact_mod_cast (by linarith : (6:ℝ) ≤ d)

theorem binary_sharp_lower (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1/12)
    (hf : CyclicFeasible 2 m d ε) : 2 ≤ (d:ℝ)^2*ε^2 := by
  by_contra! hsmall
  have hd := binary_denominator_six hm he hu hf
  obtain ⟨F,G,a,b,c,hE,h⟩ := binary_residual hf
  have hs : (∑ x, F x^2) < 11 := by exact_mod_cast (by linarith : ((∑ x, F x^2 : ℤ):ℝ) < 11)
  have hn := binary_full_support hm hd F G a b c h hs
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    (one_le_sq_iff_one_le_abs (F x)).mpr (Int.one_le_abs (hn x)))
  have h8 : 8 ≤ ∑ x, F x^2 := by norm_num [BinaryEntry] at hl; exact hl
  have h8' : (8:ℝ) ≤ ((∑ x, F x^2 : ℤ):ℝ) := by exact_mod_cast h8
  linarith

end TongWorld.ArithmeticCuts
