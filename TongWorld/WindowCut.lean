import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.Data.Matrix.Rank
import Mathlib.RingTheory.AdjoinRoot

/-! # Ranks of translates supported on an initial interval -/

namespace TongWorld.ArithmeticCuts
open Polynomial Finset

variable {n L R p : ℕ}

/-- The residues of the first L powers. -/
def windowEmb (h : L ≤ n) : Fin L ↪ ZMod n :=
  ⟨fun i => (i.val : ZMod n), by
    intro i j hij
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le h),
      ZMod.val_natCast_of_lt (j.isLt.trans_le h)] using congrArg ZMod.val hij⟩

/-- A relation C annihilating x forces the complementary factor of
the monic gcd of C and F to divide x. No separability is needed. -/
private theorem window_complement {K : Type*} [Field K] (F C x : K[X])
    (hf : F.Monic) (hc : C ≠ 0) (hd : F ∣ C*x) :
    ∃ A B : K[X], A.Monic ∧ B.Monic ∧ A*B = F ∧ B.natDegree ≤ C.natDegree ∧ A ∣ x := by
  classical
  let g := EuclideanDomain.gcd F C
  have hg : g ∣ C := EuclideanDomain.gcd_dvd_right F C
  let B := normalize g
  have hb : B.Monic := monic_normalize (ne_zero_of_dvd_ne_zero hc hg)
  have hbc : B ∣ C := normalize_dvd_iff.mpr hg
  have hbf : B ∣ F := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left F C)
  obtain ⟨A,hA⟩ := hbf
  have hm : A.Monic := hb.of_mul_monic_left (hA ▸ hf)
  refine ⟨A,B,hm,hb,(mul_comm _ _).trans hA.symm,natDegree_le_of_dvd hbc hc,?_⟩
  have hdx : F ∣ g*x := by
    unfold g
    rw [EuclideanDomain.gcd_eq_gcd_ab,add_mul]
    refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ?_
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left hd _
  have hdx' : F ∣ B*x := hdx.trans (mul_dvd_mul (dvd_normalize_iff.mpr dvd_rfl) dvd_rfl)
  rw [hA,mul_dvd_mul_iff_left hb.ne_zero] at hdx'
  exact hdx'

variable [NeZero n] [Fact p.Prime]

private theorem window_eval {k : ℕ} (x : Fin k → ZMod p) (F : Polynomial (ZMod p)) :
    AdjoinRoot.mk F (ofFn k x) =
      ∑ i, AdjoinRoot.mk F (C (x i)) * AdjoinRoot.mk F X ^ i.val := by
  rw [ofFn_eq_sum_monomial]
  simp only [← C_mul_X_pow_eq_monomial,map_sum,map_mul,map_pow]

/-- The image of a translated row in the cyclic polynomial quotient
is multiplication by the corresponding power of the root. -/
private theorem window_translate (hl : L ≤ n) (x : Fin L → ZMod p) (i : ℕ) :
    let F := (X^n-1 : Polynomial (ZMod p))
    let φ := AdjoinRoot.mk F
    ∑ k : ZMod n, φ (C (∑ j, if windowEmb hl j + (i : ZMod n) = k then x j else 0)) *
      φ X ^ k.val = φ X ^ i * φ (ofFn L x) := by
  intro F φ
  have hz : φ X ^ n = 1 := by
    have h : φ (X^n-1) = 0 := AdjoinRoot.mk_self
    rw [map_sub,map_pow,map_one] at h
    exact sub_eq_zero.mp h
  rw [window_eval]
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [apply_ite C,apply_ite φ,map_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  have he : windowEmb hl j + (i : ZMod n) = ((j.val+i:ℕ) : ZMod n) := by
    rw [Nat.cast_add]
    rfl
  rw [he,ZMod.val_natCast,← pow_eq_pow_mod _ hz,pow_add]
  unfold φ
  ac_rfl

/-- A dependence of consecutive translates is a polynomial annihilator
of the original vector in the group algebra. -/
private theorem window_relation (hl : L ≤ n) (x : Fin L → ZMod p)
    (c : Fin (R+1) → ZMod p)
    (h : ∀ k : ZMod n, (∑ i, c i *
      ∑ j, if windowEmb hl j + (i.val : ZMod n) = k then x j else 0) = 0) :
    X^n-1 ∣ ofFn (R+1) c * ofFn L x := by
  rw [← AdjoinRoot.mk_eq_zero,map_mul,window_eval,Finset.sum_mul]
  simp_rw [mul_assoc,← window_translate hl x,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [← mul_assoc,← map_mul,← Finset.sum_mul,← map_sum,h,map_zero,zero_mul]

/-- If every degree-at-most-R divisor of the period leaves a complement
of degree at least L, every nonzero vector on the first L sites has
more than R independent translates. -/
theorem window_cut (hl : L ≤ n)
    (ho : ∀ A B : Polynomial (ZMod p), A.Monic → B.Monic → A*B = X^n-1 →
      B.natDegree ≤ R → L ≤ A.natDegree)
    (x : Fin L → ZMod p) (hx : ∃ j, x j ≠ 0) :
    R < (Matrix.of fun i k : ZMod n =>
      ∑ j, if windowEmb hl j + i = k then x j else 0).rank := by
  let M := Matrix.of fun i k : ZMod n =>
    ∑ j, if windowEmb hl j + i = k then x j else 0
  let W := Submodule.span (ZMod p) (Set.range M.row)
  let v (i : Fin (R+1)) : W :=
    ⟨M.row (i.val : ZMod n),Submodule.subset_span ⟨_,rfl⟩⟩
  change R < M.rank
  rw [Matrix.rank_eq_finrank_span_row]
  by_contra! hle
  have hni : ¬LinearIndependent (ZMod p) v := by
    intro h
    have hv : Fintype.card (Fin (R+1)) ≤ R := h.fintype_card_le_finrank.trans hle
    simp at hv
  obtain ⟨c,hr,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hni
  have hc : ofFn (R+1) c ≠ 0 := by
    intro h
    apply hi
    simpa only [ofFn_coeff_eq_val_of_lt _ i.isLt,coeff_zero] using
      congrArg (fun P : Polynomial (ZMod p) => P.coeff i.val) h
  have hd : (X^n-1) ∣ ofFn (R+1) c * ofFn L x := by
    apply window_relation hl
    intro k
    have hw := congrArg W.subtype hr
    rw [map_sum,map_zero] at hw
    simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      using congrFun hw k
  have hf : (X^n-1 : Polynomial (ZMod p)).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod p) (NeZero.ne n)
  obtain ⟨A,B,ha,hb,he,hb',hdx⟩ := window_complement _ _ _ hf hc hd
  obtain ⟨j,hj⟩ := hx
  have hx' : ofFn L x ≠ 0 := by
    intro h
    apply hj
    simpa only [ofFn_coeff_eq_val_of_lt _ j.isLt,coeff_zero] using
      congrArg (fun P : Polynomial (ZMod p) => P.coeff j.val) h
  have hu := ho A B ha hb he (hb'.trans (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) c)))
  exact not_le_of_gt (ofFn_natDegree_lt (Nat.zero_le j.val |>.trans_lt j.isLt) x)
    (hu.trans (natDegree_le_of_dvd hdx hx'))

end TongWorld.ArithmeticCuts
