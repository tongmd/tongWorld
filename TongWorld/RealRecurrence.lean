import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination

/-! # Congruent monic integer polynomials with distinct real roots -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n : ℕ}

open Polynomial in
private theorem product_coefficients (d : Fin n → ℤ) :
    ∃ a : Fin n → ℤ, ∀ y : ℝ, (∏ i, (y - (d i:ℝ))) =
      (∑ i : Fin n, (a i:ℝ)*y^i.val) + y^n := by
  let P : ℤ[X] := ∏ i, (X - C (d i))
  have hd : P.natDegree = n := by
    unfold P
    rw [natDegree_finset_prod_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin]
  have hmonic : P.Monic := monic_prod_X_sub_C d _
  have hn : P.coeff n = 1 := hd ▸ hmonic.coeff_natDegree
  refine ⟨fun i => P.coeff i.val,fun y => ?_⟩
  have he := eval₂_eq_sum_range (p := P) (Int.castRingHom ℝ) y
  rw [hd,Finset.sum_range_succ,hn,map_one,one_mul,
    ← Fin.sum_univ_eq_sum_range] at he
  simpa only [P,eval₂_finset_prod,eval₂_sub,eval₂_X,eval₂_C,Int.coe_castRingHom] using he

/-- At zero perturbation exactly one linear factor changes sign on
each of the disjoint test intervals. -/
private theorem product_bracket (d : Fin n → ℤ)
    (hgap : ∀ i j, i < j → d i + 1 < d j - 1) (j : Fin n) :
    (∏ i, (((d j - 1:ℤ):ℝ) - d i)) * (∏ i, (((d j + 1:ℤ):ℝ) - d i)) < 0 := by
  rw [← Finset.prod_mul_distrib,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  apply mul_neg_of_neg_of_pos
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (Int.cast_lt.mpr (by omega)))
      (sub_pos.mpr (Int.cast_lt.mpr (by omega)))
  apply Finset.prod_pos
  intro i hi
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with h | h
  · have := hgap i j h
    exact mul_pos (sub_pos.mpr (Int.cast_lt.mpr (by omega)))
      (sub_pos.mpr (Int.cast_lt.mpr (by omega)))
  · have := hgap j i h
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (Int.cast_lt.mpr (by omega)))
      (sub_neg.mpr (Int.cast_lt.mpr (by omega)))

/-- Rescale a zero of the perturbation by the positive integer S. -/
private theorem recurrence_rescale (a c : Fin n → ℤ) (S : ℕ) (hS : 0 < S) (y : ℝ)
    (h : (∑ i : Fin n, (a i:ℝ)*y^i.val) + y^n =
      ∑ i : Fin n, (c i:ℝ) * ((S:ℝ)⁻¹)^(n-i.val) * y^i.val) :
    ((S:ℝ)*y)^n =
      ∑ i : Fin n, ((c i - a i*(S:ℤ)^(n-i.val):ℤ):ℝ)*((S:ℝ)*y)^i.val := by
  rw [mul_pow,eq_sub_of_add_eq' h,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (S:ℝ)^n = (S:ℝ)^i.val * (S:ℝ)^(n-i.val) := by
    rw [← pow_add,Nat.add_sub_of_le i.isLt.le]
  have hi : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow]
  have hz : (S:ℝ)^(n-i.val) * ((S:ℝ)⁻¹)^(n-i.val) = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ hi,one_pow]
  rw [hp]
  linear_combination (S:ℝ)^i.val * (c i:ℝ) * y^i.val * hz

/-- Every prescribed residue vector for the lower coefficients of a
monic polynomial admits a lift with a full set of distinct real roots. -/
theorem real_recurrence {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (c : Fin n → ℤ) :
    ∃ (b : Fin n → ℤ) (x : Fin n → ℝ), (∀ i, b i ≡ c i [ZMOD (M:ℤ)]) ∧
      Function.Injective x ∧ ∀ j, x j ^ n = ∑ i : Fin n, (b i:ℝ)*x j ^ i.val := by
  let d (i : Fin n) : ℤ := 4*i.val
  have hgap (i j : Fin n) (h : i < j) : d i + 1 < d j - 1 := by
    unfold d
    omega
  let l (j : Fin n) : ℝ := ((d j - 1 : ℤ):ℝ)
  let r (j : Fin n) : ℝ := ((d j + 1 : ℤ):ℝ)
  let f (z y : ℝ) := (∏ i, (y - (d i:ℝ))) -
    ∑ i : Fin n, (c i:ℝ) * z^(n-i.val) * y^i.val
  have hzero (y : ℝ) : f 0 y = ∏ i, (y - (d i:ℝ)) := by
    have h (i : Fin n) : (0:ℝ)^(n-i.val) = 0 := zero_pow (by omega)
    simp [f,h]
  have hz (y : ℝ) : Continuous (fun z => f z y) :=
    continuous_const.sub (continuous_finset_sum _ (fun i _ =>
      (continuous_const.mul (continuous_id.pow _)).mul continuous_const))
  have hy (z : ℝ) : Continuous (f z) :=
    (continuous_finset_prod _ (fun i _ => continuous_id.sub continuous_const)).sub
      (continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_id.pow _)))
  have hnear : ∀ᶠ z : ℝ in 𝓝 0, ∀ j : Fin n, f z (l j) * f z (r j) < 0 := by
    refine eventually_all.mpr fun j => ?_
    have hlt : f 0 (l j) * f 0 (r j) < 0 := by
      rw [hzero,hzero]
      exact product_bracket d hgap j
    exact ((hz (l j)).mul (hz (r j))).continuousAt.eventually (gt_mem_nhds hlt)
  have hlim : Tendsto (fun t : ℕ => ((↑(M*t:ℕ):ℝ))⁻¹) atTop (𝓝 0) := by
    simp only [Nat.cast_mul]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by exact_mod_cast hM : 0 < (M:ℝ)))
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop n).and (hlim.eventually hnear)).exists
  let S := M*t
  have hS := Nat.mul_pos hM (hn.trans_le ht)
  let z : ℝ := (S:ℝ)⁻¹
  have root (j : Fin n) : ∃ y ∈ Set.Icc (l j) (r j), f z y = 0 := by
    have hlr : l j ≤ r j := Int.cast_le.mpr (by omega)
    rcases mul_neg_iff.mp (h j) with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact intermediate_value_Icc' hlr (hy z).continuousOn ⟨hr.le,hl.le⟩
    · exact intermediate_value_Icc hlr (hy z).continuousOn ⟨hl.le,hr.le⟩
  choose y hmem he using root
  obtain ⟨a,ha⟩ := product_coefficients d
  refine ⟨fun i => c i - a i*(S:ℤ)^(n-i.val),fun j => (S:ℝ)*y j,?_,?_,?_⟩
  · intro i
    apply Int.modEq_iff_dvd.mpr
    rw [sub_sub_cancel]
    exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr
      (dvd_mul_right M t)) (by omega : n-i.val ≠ 0)) _
  · have hmono : StrictMono (fun j => (S:ℝ)*y j) := by
      intro i j hij
      apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hS)
      exact lt_of_le_of_lt (hmem i).2
        (lt_of_lt_of_le (Int.cast_lt.mpr (hgap i j hij)) (hmem j).1)
    exact hmono.injective
  · intro j
    apply recurrence_rescale a c S hS (y j)
    have hroot := sub_eq_zero.mp (he j)
    rw [← ha (y j)]
    exact hroot

end TongWorld.ArithmeticCuts
