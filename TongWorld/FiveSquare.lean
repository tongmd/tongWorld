import TongWorld.FiveCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

namespace TongWorld.ArithmeticCuts

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma five_low (a b c d e f g h : ZMod 5)
    (hy : e = 0 → f = 0 → g = 0 → h = 0 → False)
    (h0 : a*e = 0)
    (h1 : a*f + b*e = 0)
    (h2 : a*g + b*f + c*e = 0)
    (h3 : a*h + b*g + c*f + d*e = 0)
    (h4 : b*h + c*g + d*f = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra hn
    have he := (mul_eq_zero.mp h0).resolve_left hn
    have hf : f = 0 := by simpa [mul_eq_zero,he,hn] using h1
    have hg : g = 0 := by simpa [mul_eq_zero,he,hf,hn] using h2
    exact hy he hf hg (by simpa [mul_eq_zero,he,hf,hg,hn] using h3)
  refine ⟨ha, ?_⟩
  by_contra hn
  have he : e = 0 := by simpa [mul_eq_zero,ha,hn] using h1
  have hf : f = 0 := by simpa [mul_eq_zero,ha,he,hn] using h2
  have hg : g = 0 := by simpa [mul_eq_zero,ha,he,hf,hn] using h3
  exact hy he hf hg (by simpa [mul_eq_zero,he,hf,hg,hn] using h4)

private lemma five_cast {x : ℤ} (h : 5 ∣ x) : (x : ZMod 5) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mpr h

private lemma five_mul {x y : ℤ} (hx : (x : ZMod 5) = 0) (hy : (y : ZMod 5) = 0) :
    25 ∣ x*y :=
  mul_dvd_mul ((ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hx)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp hy)

/-- In the coordinate u = X - 1, reducing the fifth and sixth powers introduces
multiples of five in the first two coefficients that are detected modulo 25. -/
private lemma five_coeff (a b c d e f g h : ℤ)
    (hx : (a : ZMod 5) = 0 → (b : ZMod 5) = 0 → (c : ZMod 5) = 0 → (d : ZMod 5) = 0 → False)
    (hy : (e : ZMod 5) = 0 → (f : ZMod 5) = 0 → (g : ZMod 5) = 0 → (h : ZMod 5) = 0 → False)
    (h0 : 25 ∣ a*e)
    (h1 : 25 ∣ a*f + b*e - 5*(c*h+d*g) + 25*(d*h))
    (h2 : 25 ∣ a*g + b*f + c*e - 10*(c*h+d*g) + 45*(d*h))
    (h3 : 25 ∣ a*h + b*g + c*f + d*e - 10*(c*h+d*g) + 40*(d*h))
    (h4 : 25 ∣ b*h + c*g + d*f - 5*(c*h+d*g) + 15*(d*h)) : False := by
  have r0 := five_cast (x := a*e) (by omega)
  have r1 := five_cast (x := a*f + b*e) (by omega)
  have r2 := five_cast (x := a*g + b*f + c*e) (by omega)
  have r3 := five_cast (x := a*h + b*g + c*f + d*e) (by omega)
  have r4 := five_cast (x := b*h + c*g + d*f) (by omega)
  simp only [Int.cast_add, Int.cast_mul] at r0 r1 r2 r3 r4
  obtain ⟨ha,hb⟩ := five_low _ _ _ _ _ _ _ _ hy r0 r1 r2 r3 r4
  obtain ⟨he,hf⟩ := five_low e f g h a b c d hx (by linear_combination r0)
    (by linear_combination r1) (by linear_combination r2)
    (by linear_combination r3) (by linear_combination r4)
  have r5 := five_cast (x := c*h + d*g) (by
    have := five_mul ha hf
    have := five_mul hb he
    omega)
  simp only [Int.cast_add, Int.cast_mul] at r5
  have hcg : (c : ZMod 5) * g = 0 := by simpa [hb,hf] using r4
  have hc : (c : ZMod 5) = 0 := by
    by_contra hn
    have hg := (mul_eq_zero.mp hcg).resolve_left hn
    exact hy he hf hg (by simpa [mul_eq_zero,hg,hn] using r5)
  have hd : (d : ZMod 5) ≠ 0 := hx ha hb hc
  have hg : (g : ZMod 5) = 0 := by simpa [mul_eq_zero,hc,hd] using r5
  have r6 := five_cast (x := d*h) (by
    have := five_mul ha hg
    have := five_mul hb hf
    have := five_mul hc he
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (c*h+d*g) 5).mp
      (by simpa only [Int.cast_add, Int.cast_mul] using r5)
    omega)
  exact hy he hf hg (by simpa [mul_eq_zero,hd] using r6)

private lemma five_primitive (x : Fin 4 → ℤ) (hx : ∃ j, (x j : ZMod 5) ≠ 0) :
    ((x 0 + x 1 + x 2 + x 3 : ℤ) : ZMod 5) = 0 →
    ((x 1 + 2*x 2 + 3*x 3 : ℤ) : ZMod 5) = 0 →
    ((x 2 + 3*x 3 : ℤ) : ZMod 5) = 0 → (x 3 : ZMod 5) = 0 → False := by
  intro h0 h1 h2 h3
  have hx2 : (x 2 : ZMod 5) = 0 := by simpa [h3] using h2
  have hx1 : (x 1 : ZMod 5) = 0 := by simpa [h3,hx2] using h1
  have hx0 : (x 0 : ZMod 5) = 0 := by simpa [h3,hx2,hx1] using h0
  obtain ⟨i,hi⟩ := hx
  fin_cases i <;> exact hi (by first | exact hx0 | exact hx1 | exact hx2 | exact h3)

/-- Two integer vectors on the four indicated sites, both nonzero modulo five,
cannot have zero cyclic convolution modulo 25. -/
theorem five_square_cut (x : Fin 4 → ℤ) (hx : ∃ j, (x j : ZMod 5) ≠ 0)
    (y : Fin 4 → ℤ) (hy : ∃ k, (y k : ZMod 5) ≠ 0) :
    ¬ ∀ z : ZMod 5, (5 : ℤ)^2 ∣
      ∑ j, ∑ k, if fiveEmb j + fiveEmb k = z then x j * y k else 0 := by
  intro h
  obtain ⟨r,hr⟩ := h 0
  obtain ⟨s,hs⟩ := h 1
  obtain ⟨t,ht⟩ := h 2
  obtain ⟨u,hu⟩ := h 3
  obtain ⟨v,hv⟩ := h 4
  simp (config := { decide := true }) only [Fin.sum_univ_four, if_true, if_false, zero_add,
    add_zero] at hr hs ht hu hv
  refine five_coeff _ _ _ _ _ _ _ _ (five_primitive x hx) (five_primitive y hy) ?_ ?_ ?_ ?_ ?_
  · refine ⟨r + s + t + u + v, ?_⟩
    linear_combination hr + hs + ht + hu + hv
  · refine ⟨s + 2*t + 3*u + 4*v, ?_⟩
    linear_combination hs + 2*ht + 3*hu + 4*hv
  · refine ⟨t + 3*u + 6*v, ?_⟩
    linear_combination ht + 3*hu + 6*hv
  · refine ⟨u + 4*v, ?_⟩
    linear_combination hu + 4*hv
  · refine ⟨v, ?_⟩
    linear_combination hv

end TongWorld.ArithmeticCuts
