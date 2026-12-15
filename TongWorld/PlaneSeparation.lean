import TongWorld.PlaneClasses
import TongWorld.ExponentRatio

/-! # Equal order, different growth rates in the same residue class -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {p m L r : ℕ} [Fact p.Prime]

/-- When the exponents differ, the plane always has the larger one. -/
theorem plane_larger (h : planeExponent p m L r ≠ classExponent (p^2) m L r) :
    planeExponent p m L r = p^2 ∧ classExponent (p^2) m L r = p^2-1 := by
  have hc : Nat.gcd (Nat.gcd (p^2) m) L ∣ r := by
    by_contra hn
    have hm : p ∣ m := by
      by_contra hn'
      have hg := (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn').pow_left 2).gcd_eq_one
      simp [hg] at hn
    have hr : ¬ Nat.gcd (p^2) L ∣ r := fun hd =>
      hn ((Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _)).trans hd)
    exact h (by rw [planeExponent,if_pos ⟨hm,hr⟩,classExponent,if_neg hn])
  have he : classExponent (p^2) m L r = p^2-1 := if_pos hc
  refine ⟨?_,he⟩
  unfold planeExponent
  split
  · rfl
  · exact (h (by rw [he,planeExponent,if_neg (by assumption)])).elim

/-- A class witnessing separation for every prime. -/
theorem prime_square_exponents :
    planeExponent p p (p^2) p = p^2 ∧ classExponent (p^2) p (p^2) p = p^2-1 := by
  have hp : p.Prime := Fact.out
  have hn : ¬ p^2 ∣ p := by
    intro hd
    have hh := Nat.le_of_dvd hp.pos hd
    nlinarith [hp.two_le]
  have hd : p ∣ p^2 := dvd_pow_self _ (by decide)
  simp [planeExponent,classExponent,Nat.gcd_eq_left hd,Nat.gcd_eq_right hd,hn]

/-- The cost of using the plane in a separating class is one inverse tolerance. -/
theorem plane_ratio_bounds (hm : 2 ≤ m) (hL : 0 < L)
    (h : planeExponent p m L r ≠ classExponent (p^2) m L r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ ((classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ) /
        (classMinimum (@cyclicDecoder (p^2)) m L r ε:ℝ))*ε ∧
      ((classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ) /
        (classMinimum (@cyclicDecoder (p^2)) m L r ε:ℝ))*ε ≤ b := by
  obtain ⟨hp,hc⟩ := plane_larger h
  have ha := cyclic_class_bounds (plane_size (p := p)) hm hL r
  have hb := plane_class_bounds (p := p) hm hL r
  rw [hc] at ha
  rw [hp] at hb
  exact exponent_ratio_bounds (lt_of_lt_of_le (by decide : 0 < 2) plane_size) ha hb

theorem plane_ratio_top (hm : 2 ≤ m) (hL : 0 < L)
    (h : planeExponent p m L r ≠ classExponent (p^2) m L r) :
    Tendsto (fun ε : ℝ => (classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ) /
      (classMinimum (@cyclicDecoder (p^2)) m L r ε:ℝ)) (𝓝[>] 0) atTop := by
  obtain ⟨hp,hc⟩ := plane_larger h
  have ha := cyclic_class_bounds (plane_size (p := p)) hm hL r
  have hb := plane_class_bounds (p := p) hm hL r
  rw [hc] at ha
  rw [hp] at hb
  exact exponent_ratio_top (lt_of_lt_of_le (by decide : 0 < 2) plane_size) ha hb

theorem prime_square_separation :
    Tendsto (fun ε : ℝ => (classMinimum (fun i j : PrimePlane p => i+j) p (p^2) p ε:ℝ) /
      (classMinimum (@cyclicDecoder (p^2)) p (p^2) p ε:ℝ)) (𝓝[>] 0) atTop := by
  have hp : p.Prime := Fact.out
  apply plane_ratio_top hp.two_le (pow_pos hp.pos 2)
  rw [(prime_square_exponents (p := p)).1,prime_square_exponents.2]
  have ht := plane_size (p := p)
  omega

end TongWorld.ArithmeticCuts
