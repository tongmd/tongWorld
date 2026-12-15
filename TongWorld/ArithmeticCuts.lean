import Mathlib.Data.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic obstructions on one cut of a finite record

A factorization through J interface labels is allowed arbitrary real factors.
An integral multiple of any modulus greater than one is invisible to the
congruence test. The other error may delete whole rows. Its cost is bounded
by squared Euclidean error in units of the coefficient grid. This estimate
is most useful on a coarse grid, and makes no uniform claim as the grid
spacing tends to zero.
-/

namespace TongWorld.ArithmeticCuts
open scoped Classical
open Matrix
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Reducing the determinant modulo m works also for composite m. -/
theorem congruent_identity {m : ℕ} (hm : 1 < m)
    (A : Matrix I I ℤ) (ha : (Int.castRingHom (ZMod m)).mapMatrix A = 1) :
    ((Int.castRingHom ℝ).mapMatrix A).rank = Fintype.card I := by
  haveI : Fact (1 < m) := ⟨hm⟩
  have hd : A.det ≠ 0 := by
    intro hz
    have h := (Int.castRingHom (ZMod m)).map_det A
    rw [ha, hz, map_zero, det_one] at h
    exact zero_ne_one h
  apply Matrix.rank_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr (by change (A.det : ℝ) ≠ 0; exact_mod_cast hd)

/-- Squared Frobenius error in grid units. -/
def energy (E : Matrix I I ℤ) : ℝ := ∑ i, ∑ j, (E i j : ℝ)^2

def intact (E : Matrix I I ℤ) : Finset I :=
  Finset.univ.filter fun i => ∀ j, E i j = 0

omit [DecidableEq I] in
theorem lost_rows (E : Matrix I I ℤ) :
    (Fintype.card I : ℝ) ≤ ((intact E).card : ℝ) + energy E := by
  have hh : ∀ i, (1 : ℝ) ≤ (if ∀ j, E i j = 0 then 1 else 0) +
      ∑ j, (E i j : ℝ)^2 := by
    intro i
    split
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rename_i h
      obtain ⟨j, hj⟩ := not_forall.mp h
      rw [zero_add]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => (E i j : ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      have hi : (1 : ℤ) ≤ (E i j)^2 := by
        rcases lt_or_gt_of_ne hj with h | h
        · nlinarith [show E i j ≤ -1 by omega]
        · nlinarith [show 1 ≤ E i j by omega]
      change (1 : ℝ) ≤ (E i j : ℝ)^2; exact_mod_cast hi
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  simpa only [intact, energy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hsum

/-- Two independent error allowances. The matrices of the factorization need
not have integral entries, and the modular error has no norm restriction. -/
theorem interface_bound {m : ℕ} (hm : 1 < m) (L : Matrix I J ℝ) (R : Matrix J I ℝ)
    (G E : Matrix I I ℤ) (δ : ℝ)
    (h : ∀ i j, (L * R) i j + (m : ℝ) * G i j + δ * E i j = if i = j then 1 else 0) :
    (Fintype.card I : ℝ) ≤ (Fintype.card J : ℝ) + energy E := by
  let S := intact E
  let A : Matrix S S ℤ := Matrix.of fun i j =>
    (if i = j then 1 else 0) - (m : ℤ) * G i j
  have ha : (Int.castRingHom (ZMod m)).mapMatrix A = 1 := by
    ext i j
    change (↑((if i = j then 1 else 0 : ℤ) - (m : ℤ) * G i j) : ZMod m) = _
    simp [Matrix.one_apply, ZMod.natCast_self, apply_ite Int.cast]
  have hb : (Int.castRingHom ℝ).mapMatrix A =
      (L * R).submatrix (fun i : S => i.val) (fun j : S => j.val) := by
    ext i j
    have he := (Finset.mem_filter.mp i.property).2 j
    have hij := h i j
    rw [he, Int.cast_zero, mul_zero, add_zero] at hij
    change (↑((if i = j then 1 else 0 : ℤ) - (m : ℤ) * G i j) : ℝ) = (L * R) i j
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, eq_sub_iff_add_eq.mpr hij]
    simp only [Subtype.val_inj, apply_ite Int.cast, Int.cast_one, Int.cast_zero]
  have hr := congruent_identity hm A ha
  rw [hb, Matrix.submatrix_mul L R _ id _ Function.bijective_id, Fintype.card_coe] at hr
  have hle : S.card ≤ Fintype.card J := by
    rw [← hr]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  refine (lost_rows E).trans (add_le_add ?_ le_rfl)
  change (S.card : ℝ) ≤ _
  exact_mod_cast hle


section Triangle

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- A real triangle network. No bound on individual coefficients is imposed. -/
def triangle (a : I → X → Y → ℝ) (b : I → Y → Z → ℝ) (c : I → Z → X → ℝ)
    (i j k : I) : ℝ := ∑ x, ∑ y, ∑ z, a i x y * b j y z * c k z x

def errorMass (e : I → I → I → ℤ) : ℝ := ∑ i, ∑ j, ∑ k, (e i j k : ℝ)^2

omit [DecidableEq I] in
theorem rotate_mass (e : I → I → I → ℤ) :
    errorMass (fun j k i => e i j k) = errorMass e := by
  unfold errorMass
  rw [Finset.sum_comm (f := fun i j => ∑ k, (e i j k : ℝ)^2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype I] [DecidableEq I] in
theorem rotate (a : I → X → Y → ℝ) (b : I → Y → Z → ℝ) (c : I → Z → X → ℝ)
    (i j k : I) : triangle b c a j k i = triangle a b c i j k := by
  unfold triangle
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Copying one index with two independent errors. -/
def Approximates (a : I → X → Y → ℝ) (b : I → Y → Z → ℝ) (c : I → Z → X → ℝ)
    (g e : I → I → I → ℤ) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ i j k, triangle a b c i j k + (m : ℝ) * g i j k + δ * e i j k =
    if i = j ∧ j = k then 1 else 0

variable {a : I → X → Y → ℝ} {b : I → Y → Z → ℝ} {c : I → Z → X → ℝ}
   {g e : I → I → I → ℤ} {m : ℕ} {δ : ℝ}

omit [Fintype I] in
theorem Approximates.rotate_once (h : Approximates a b c g e m δ) :
    Approximates b c a (fun j k i => g i j k) (fun j k i => e i j k) m δ := by
  intro j k i
  rw [rotate a b c i j k, h i j k]
  by_cases hij : i = j
  · subst j; simp [eq_comm]
  · by_cases hjk : j = k
    · subst k; simp [hij, Ne.symm hij]
    · simp [hij, hjk]

theorem interface_triangle (hm : 1 < m) (h : Approximates a b c g e m δ) :
    (Fintype.card I : ℝ) - errorMass e ≤ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
  let L : Matrix I (X × Y) ℝ := Matrix.of fun i p => a i p.1 p.2
  let R : Matrix (X × Y) I ℝ := Matrix.of fun p j => ∑ z, b j p.2 z * c j z p.1
  let E : Matrix I I ℤ := Matrix.of fun i j => e i j j
  let G : Matrix I I ℤ := Matrix.of fun i j => g i j j
  have ht (i j : I) : (L * R) i j = triangle a b c i j j := by
    simp [Matrix.mul_apply, L, R, Fintype.sum_prod_type, triangle, Finset.mul_sum, mul_assoc]
  have hi := interface_bound hm L R G E δ (fun i j => by
    rw [ht]; simpa [G, E] using h i j j)
  rw [Fintype.card_prod, Nat.cast_mul] at hi
  have he : energy E ≤ errorMass e :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.single_le_sum (f := fun k => (e i j k : ℝ)^2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)
  linarith

/-- A simultaneous product obstruction from all three two-way cuts. -/
theorem triangle_capacity (hm : 1 < m) (h : Approximates a b c g e m δ) :
    ((Fintype.card I : ℝ) - errorMass e)^3 ≤
      ((Fintype.card X : ℝ) * Fintype.card Y * Fintype.card Z)^2 := by
  have h₁ := interface_triangle hm h
  have h₂ := interface_triangle hm h.rotate_once
  have h₃ := interface_triangle hm h.rotate_once.rotate_once
  rw [rotate_mass e] at h₂
  rw [rotate_mass (fun j k i => e i j k), rotate_mass e] at h₃
  rcases le_total ((Fintype.card I : ℝ) - errorMass e) 0 with hn | hp
  · rw [pow_succ]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn) (sq_nonneg _)
  calc
    _ = ((Fintype.card I : ℝ) - errorMass e) *
        ((Fintype.card I : ℝ) - errorMass e) * ((Fintype.card I : ℝ) - errorMass e) := by ring
    _ ≤ ((Fintype.card X : ℝ) * Fintype.card Y) *
        ((Fintype.card Y : ℝ) * Fintype.card Z) *
        ((Fintype.card Z : ℝ) * Fintype.card X) := by gcongr
    _ = _ := by ring


private theorem dyadic_interface {n k : ℕ} {e : ℝ}
    (he : 2 * e < (2 : ℝ)^n) (h : (2 : ℝ)^n - e ≤ 2^k) : n ≤ k := by
  by_contra! hnk
  have hc := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k+1 ≤ n from hnk)
  rw [pow_succ] at hc
  linarith

/-- Exact integer bit rounding. Fewer than half the shared records' worth of
squared grid error leaves the full three-cut bit bound, at finite size. -/
theorem triangle_bits {n x y z : ℕ} (hm : 1 < m)
    (h : Approximates a b c g e m δ) (he : 2 * errorMass e < (2:ℝ)^n)
    (hi : Fintype.card I = 2^n) (hx : Fintype.card X = 2^x)
    (hy : Fintype.card Y = 2^y) (hz : Fintype.card Z = 2^z) :
    3 * n ≤ 2 * (x + y + z) := by
  have h₁ := interface_triangle hm h
  have h₂ := interface_triangle hm h.rotate_once
  have h₃ := interface_triangle hm h.rotate_once.rotate_once
  rw [rotate_mass e] at h₂
  rw [rotate_mass (fun j k i => e i j k), rotate_mass e] at h₃
  simp only [hi, hx, hy, hz, Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at h₁ h₂ h₃
  have hx' := dyadic_interface he h₁
  have hy' := dyadic_interface he h₂
  have hz' := dyadic_interface he h₃
  omega

end Triangle
end
end TongWorld.ArithmeticCuts
