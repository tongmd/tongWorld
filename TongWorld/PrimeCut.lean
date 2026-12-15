import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup

/-! # Row differences of translates on a group of prime order -/

namespace TongWorld.ArithmeticCuts

open Finset MulAction

/-- All but the last residue of a cycle of prime order. -/
def primeEmb {n : ℕ} (hn : n.Prime) : Fin (n-1) ↪ ZMod n :=
  ⟨fun j => (j.val : ZMod n), by
    intro i j hij
    apply Fin.ext
    have h : n-1 < n := Nat.sub_lt hn.pos Nat.one_pos
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans h),ZMod.val_natCast_of_lt (j.isLt.trans h)]
      using congrArg ZMod.val hij⟩

/-- Translation on a nonzero space of zero-sum functions has just one
fixed point, so its cardinality is one modulo the group order. -/
private theorem prime_space_rank {I K : Type*} [Fintype I] [AddCommGroup I]
    [Fintype K] [Field K] {R : ℕ} (hn : (Fintype.card I).Prime)
    (hne : (Fintype.card I : K) ≠ 0)
    (hp : ∀ j : ℕ, 0 < j → j ≤ R → ¬ (Fintype.card K)^j ≡ 1 [MOD Fintype.card I])
    (W : Submodule K (I → K)) (hw : ∃ w : W, w ≠ 0)
    (h0 : ∀ w ∈ W, ∑ k, w k = 0)
    (hs : ∀ (t : I) (w : I → K), w ∈ W → (fun k => w (k+t)) ∈ W) :
    R < Module.finrank K W := by
  letI : MulAction (Multiplicative I) W :=
    { smul := fun g w => ⟨fun k => w.val (k + g.toAdd), hs g.toAdd w.val w.property⟩
      one_smul := by
        intro w
        apply Subtype.ext
        funext k
        change w.val (k+0) = w.val k
        rw [add_zero]
      mul_smul := by
        intro g h w
        apply Subtype.ext
        funext k
        change w.val (k + (g.toAdd + h.toAdd)) = w.val (k + g.toAdd + h.toAdd)
        rw [add_assoc] }
  have hfixed : Nat.card (fixedPoints (Multiplicative I) W) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨0, mem_fixedPoints.mpr (fun _ => rfl)⟩, ?_⟩
    rintro ⟨w,hw⟩
    have hconst (k : I) : w.val k = w.val 0 := by
      have he := congrArg (fun y : W => y.val 0) ((mem_fixedPoints.mp hw) (Multiplicative.ofAdd k))
      change w.val (0+k) = w.val 0 at he
      rwa [zero_add] at he
    have hsum := h0 w.val w.property
    simp only [hconst, sum_const, card_univ, nsmul_eq_mul] at hsum
    have hw0 := (mul_eq_zero.mp hsum).resolve_left hne
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact (hconst k).trans hw0
  letI : Fact (Fintype.card I).Prime := ⟨hn⟩
  have hg : IsPGroup (Fintype.card I) (Multiplicative I) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative I ≃ I),
      Nat.card_eq_fintype_card,pow_one])
  have hc := hg.card_modEq_card_fixedPoints W
  rw [hfixed,Module.natCard_eq_pow_finrank (K := K),Nat.card_eq_fintype_card (α := K)] at hc
  have hpos : 0 < Module.finrank K W := Module.finrank_pos_iff_exists_ne_zero.mpr hw
  exact lt_of_not_ge fun h => hp _ hpos h hc

/-- Over a finite field, every nonzero vector supported on a proper subset
has a matrix of translates of rank at least the order of the field size
modulo the prime group size. -/
theorem prime_field_cut {I J K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype J] [Fintype K] [Field K] {R : ℕ} (σ : J ↪ I)
    (hJ : Fintype.card J < Fintype.card I) (hn : (Fintype.card I).Prime)
    (hne : (Fintype.card I : K) ≠ 0)
    (hp : ∀ j : ℕ, 0 < j → j ≤ R → ¬ (Fintype.card K)^j ≡ 1 [MOD Fintype.card I])
    (x : J → K) (hx : ∃ j, x j ≠ 0) :
    R < (Matrix.of fun i k : I => ∑ j, if σ j + i = k then x j else 0).rank := by
  have hnonsurj : ¬ Function.Surjective σ :=
    fun h => not_le_of_gt hJ (Fintype.card_le_of_surjective σ h)
  unfold Function.Surjective at hnonsurj
  push_neg at hnonsurj
  obtain ⟨z,hz⟩ := hnonsurj
  let A : Matrix I I K :=
    Matrix.of fun i k => ∑ j, if σ j + i = k then x j else 0
  let W := Submodule.span K (Set.range (fun ij : I × I =>
    A.row ij.1 - A.row ij.2))
  have hmem (i j : I) : A.row i - A.row j ∈ W := Submodule.subset_span ⟨(i,j), rfl⟩
  change R < A.rank
  rw [Matrix.rank_eq_finrank_span_row]
  refine lt_of_lt_of_le (prime_space_rank hn hne hp W ?_ ?_ ?_) (Submodule.finrank_mono ?_)
  · obtain ⟨j,hj⟩ := hx
    have ha : A.row (-σ j) 0 = x j := by
      classical
      change (∑ l, if σ l + -σ j = 0 then x l else 0) = _
      simp [add_neg_eq_zero, σ.injective.eq_iff]
    have hb : A.row (-z) 0 = 0 := by
      change (∑ l, if σ l + -z = 0 then x l else 0) = 0
      simp [add_neg_eq_zero, hz]
    refine ⟨⟨_,hmem (-σ j) (-z)⟩, fun h => hj ?_⟩
    have h' := congrArg (fun w : W => w.val 0) h
    change A.row (-σ j) 0 - A.row (-z) 0 = 0 at h'
    simpa only [ha, hb, sub_zero] using h'
  · have hsum (i : I) : ∑ k, A.row i k = ∑ j, x j := by
      change (∑ k, ∑ j, if σ j + i = k then x j else 0) = _
      rw [sum_comm]
      simp
    intro w hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hv
      simp only [Pi.sub_apply, sum_sub_distrib, hsum, sub_self]
    | zero => simp
    | add a b _ _ ha hb => simp [sum_add_distrib, ha, hb]
    | smul a x _ hx => simp [← mul_sum, hx]
  · have hrow (i t : I) : (fun k => A.row i (k+t)) = A.row (i-t) := by
      funext k
      change (∑ j, if σ j + i = k+t then x j else 0) =
        ∑ j, if σ j + (i-t) = k then x j else 0
      simp only [← add_sub_assoc, sub_eq_iff_eq_add]
    intro t w hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hv
      change ((fun k => A.row i (k+t)) - (fun k => A.row j (k+t))) ∈ W
      rw [hrow,hrow]
      exact hmem _ _
    | zero => exact W.zero_mem
    | add a b _ _ ha hb => exact W.add_mem ha hb
    | smul a x _ hx => exact W.smul_mem a hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i,rfl⟩) (Submodule.subset_span ⟨j,rfl⟩)

/-- On a prime cycle, if the characteristic has no return to one
through exponent R, the first n−1 shifts satisfy the rank test. -/
theorem prime_cut {n p R : ℕ} [Fact p.Prime] (hn : n.Prime) (hne : p ≠ n)
    (hp : ∀ j : ℕ, 0 < j → j ≤ R → ¬ p^j ≡ 1 [MOD n])
    (x : Fin (n-1) → ZMod p) (hx : ∃ j, x j ≠ 0) :
    letI : NeZero n := ⟨hn.ne_zero⟩
    R < (Matrix.of fun i k : ZMod n => ∑ j, if primeEmb hn j + i = k then x j else 0).rank := by
  letI : NeZero n := ⟨hn.ne_zero⟩
  refine prime_field_cut (primeEmb hn) ?_ ?_ ?_ ?_ x hx
  · rw [Fintype.card_fin,ZMod.card]
    exact Nat.sub_lt hn.pos Nat.one_pos
  · rwa [ZMod.card]
  · rw [ZMod.card,Ne,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq Fact.out hn).mp h)
  · rwa [ZMod.card,ZMod.card]

/-- On seven sites over the field of two elements the four nonzero
coefficients of (1+X)(1+X+X³) give a translate matrix of rank exactly
three. Thus the rank test for all first six sites cannot reach R = 3. -/
theorem prime_cut_seven_binary :
    ∃ x : Fin (7-1) → ZMod 2, (∃ j, x j ≠ 0) ∧
      (Matrix.of fun i k : ZMod 7 =>
        ∑ j, if primeEmb Nat.prime_seven j + i = k then x j else 0).rank = 3 := by
  let x : Fin (7-1) → ZMod 2 := ![1,0,1,1,1,0]
  have hx : ∃ j, x j ≠ 0 := ⟨0,one_ne_zero⟩
  refine ⟨x,hx,le_antisymm ?_ ?_⟩
  · let l : Fin 7 → Fin 3 → ZMod 2 :=
      ![![1,0,0],![0,1,0],![0,0,1],![1,0,1],![1,1,1],![1,1,0],![0,1,1]]
    let b : Fin 3 → Fin 7 → ZMod 2 :=
      ![![1,0,1,1,1,0,0],![0,1,0,1,1,1,0],![0,0,1,0,1,1,1]]
    let L := Matrix.of fun (i : ZMod 7) j => l ⟨i.val,i.val_lt⟩ j
    let B := Matrix.of fun j (k : ZMod 7) => b j ⟨k.val,k.val_lt⟩
    have h : (Matrix.of fun i k : ZMod 7 =>
        ∑ j, if primeEmb Nat.prime_seven j + i = k then x j else 0) = L*B := by
      apply Matrix.ext
      dsimp only [L,B,l,b,x,Matrix.of_apply,Matrix.mul_apply]
      decide
    rw [h]
    simpa only [Fintype.card_fin] using
      (Matrix.rank_mul_le_left L B).trans (Matrix.rank_le_card_width L)
  · letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply prime_cut (R := 2) Nat.prime_seven (by decide) _ x hx
    intro j hj hj'
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> decide

end TongWorld.ArithmeticCuts
