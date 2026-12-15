import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.NormNum

namespace TongWorld.ArithmeticCuts

open Finset MulAction

/-- The four sites obtained by omitting the last element of the cyclic group of order five. -/
def fiveEmb : Fin 4 ↪ ZMod 5 :=
  ⟨fun j => (j.val : ZMod 5), by
    exact (show ∀ i j : Fin 4, (i.val : ZMod 5) = (j.val : ZMod 5) → i = j by decide)⟩

private theorem fiveEmb_ne (i : Fin 4) : fiveEmb i ≠ 4 :=
  (show ∀ j : Fin 4, fiveEmb j ≠ 4 by decide) i

/-- Every nonzero translation-invariant space of zero-sum functions has dimension at least
four when the order of the characteristic modulo five is four. -/
private theorem five_rank {p : ℕ} [Fact p.Prime] (hp : p % 5 = 2 ∨ p % 5 = 3)
    (W : Submodule (ZMod p) (ZMod 5 → ZMod p)) (hn : ∃ w : W, w ≠ 0)
    (h0 : ∀ w ∈ W, ∑ k, w k = 0)
    (hs : ∀ (t : ZMod 5) (w : ZMod 5 → ZMod p), w ∈ W → (fun k => w (k+t)) ∈ W) :
    3 < Module.finrank (ZMod p) W := by
  letI : MulAction (Multiplicative (ZMod 5)) W :=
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
  have hfixed : Nat.card (fixedPoints (Multiplicative (ZMod 5)) W) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨0, mem_fixedPoints.mpr (fun _ => rfl)⟩, ?_⟩
    rintro ⟨w,hw⟩
    have hconst (k : ZMod 5) : w.val k = w.val 0 := by
      have he := congrArg (fun y : W => y.val 0) ((mem_fixedPoints.mp hw) (Multiplicative.ofAdd k))
      change w.val (0+k) = w.val 0 at he
      rwa [zero_add] at he
    have hsum := h0 w.val w.property
    simp only [hconst, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have hp5 : ((5 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
      intro hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h|h
      · exact (Fact.out : Nat.Prime p).ne_one h
      · omega
    have hw0 := (mul_eq_zero.mp hsum).resolve_left hp5
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact (hconst k).trans hw0
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hg : IsPGroup 5 (Multiplicative (ZMod 5)) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 5) ≃ ZMod 5),
      Nat.card_eq_fintype_card, ZMod.card, pow_one])
  have hc := hg.card_modEq_card_fixedPoints W
  rw [hfixed, Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at hc
  have hpos : 0 < Module.finrank (ZMod p) W := Module.finrank_pos_iff_exists_ne_zero.mpr hn
  change p ^ Module.finrank (ZMod p) W % 5 = 1 % 5 at hc
  rw [Nat.pow_mod] at hc
  by_contra! h
  have hd : Module.finrank (ZMod p) W = 1 ∨ Module.finrank (ZMod p) W = 2 ∨
      Module.finrank (ZMod p) W = 3 := by omega
  rcases hp with hp|hp <;> rcases hd with hd|hd|hd <;> rw [hp,hd] at hc <;> norm_num at hc

/-- A nontrivial combination of the four shifts has rank at least four. -/
theorem five_cut_four {p : ℕ} [Fact p.Prime] (hp : p % 5 = 2 ∨ p % 5 = 3)
    (x : Fin 4 → ZMod p) (hx : ∃ j, x j ≠ 0) :
    3 < (Matrix.of fun i k : ZMod 5 => ∑ j, if fiveEmb j + i = k then x j else 0).rank := by
  let A : Matrix (ZMod 5) (ZMod 5) (ZMod p) :=
    Matrix.of fun i k => ∑ j, if fiveEmb j + i = k then x j else 0
  let W := Submodule.span (ZMod p) (Set.range (fun ij : ZMod 5 × ZMod 5 =>
    A.row ij.1 - A.row ij.2))
  have hmem (i j : ZMod 5) : A.row i - A.row j ∈ W := Submodule.subset_span ⟨(i,j), rfl⟩
  change 3 < A.rank
  rw [Matrix.rank_eq_finrank_span_row]
  refine lt_of_lt_of_le (five_rank hp W ?_ ?_ ?_) (Submodule.finrank_mono ?_)
  · obtain ⟨j,hj⟩ := hx
    have ha : A.row (-fiveEmb j) 0 = x j := by
      change (∑ l, if fiveEmb l + -fiveEmb j = 0 then x l else 0) = _
      simp [add_neg_eq_zero, fiveEmb.injective.eq_iff]
    have hb : A.row (-4) 0 = 0 := by
      change (∑ l, if fiveEmb l + -4 = 0 then x l else 0) = 0
      simp [add_neg_eq_zero, fiveEmb_ne]
    refine ⟨⟨_,hmem (-fiveEmb j) (-4)⟩, fun h => hj ?_⟩
    have h' := congrArg (fun w : W => w.val 0) h
    change A.row (-fiveEmb j) 0 - A.row (-4) 0 = 0 at h'
    simpa only [ha, hb, sub_zero] using h'
  · have hsum (i : ZMod 5) : ∑ k, A.row i k = ∑ j, x j := by
      change (∑ k, ∑ j, if fiveEmb j + i = k then x j else 0) = _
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
  · have hrow (i t : ZMod 5) : (fun k => A.row i (k+t)) = A.row (i-t) := by
      funext k
      change (∑ j, if fiveEmb j + i = k+t then x j else 0) =
        ∑ j, if fiveEmb j + (i-t) = k then x j else 0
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

theorem five_cut {p : ℕ} [Fact p.Prime] (hp : p % 5 = 2 ∨ p % 5 = 3)
    (x : Fin 4 → ZMod p) (hx : ∃ j, x j ≠ 0) :
    2 < (Matrix.of fun i k : ZMod 5 => ∑ j, if fiveEmb j + i = k then x j else 0).rank :=
  lt_trans (by decide : 2 < 3) (five_cut_four hp x hx)

end TongWorld.ArithmeticCuts
