import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic

/-! # Adjugate equations and a common arithmetic progression -/

namespace TongWorld.ArithmeticCuts
open Matrix

/-- The column of the adjugate at a unit entry of the left vector
and all its double translates satisfy the resolvent equation.
Their pairing with the left vector is the determinant itself. -/
theorem deformed_equation {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (R : I → Matrix I I ℤ) (z : I) (l : I → ℤ)
    (hz : l z = 1) (hl : l ᵥ* A = 0) (hR : ∀ i, A*R i = R i*A)
    (hf : ∀ i, l ᵥ* R i = l) (t : ℕ) :
    let D := (1 + (t:ℤ) • A).det
    let e : I → ℤ := Pi.single z 1
    (t:ℤ) ∣ D - 1 ∧ ∃ r : I → ℤ, r + (t:ℤ) • (A *ᵥ r) = D • e ∧
      ∀ j k, let v := R j *ᵥ (R k *ᵥ r)
             l ⬝ᵥ v = D ∧ v + (t:ℤ) • (A *ᵥ v) = D • (R j *ᵥ (R k *ᵥ e)) := by
  intro D e
  let B := 1 + (t:ℤ) • A
  constructor
  · let φ := Int.castRingHom (ZMod t)
    have hmat : φ.mapMatrix B = 1 := by
      ext i j
      change (B i j : ZMod t) = (1 : Matrix I I (ZMod t)) i j
      simp only [B,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,
        Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero,Matrix.one_apply,
        apply_ite Int.cast,Int.cast_one,Int.cast_zero]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).mp
    rw [Int.cast_sub,Int.cast_one]
    change φ B.det - 1 = 0
    rw [RingHom.map_det,hmat,Matrix.det_one,sub_self]
  let r := B.adjugate *ᵥ e
  have hr : r + (t:ℤ) • (A *ᵥ r) = D • e := by
    calc
      _ = B *ᵥ r := by
        unfold B
        rw [add_mulVec,one_mulVec,smul_mulVec_assoc]
      _ = _ := by
        unfold r
        rw [mulVec_mulVec,mul_adjugate,smul_mulVec_assoc,one_mulVec]
  have he : l ⬝ᵥ e = 1 := by simp [e,dotProduct_single,hz]
  have hp : l ⬝ᵥ r = D := by
    have h := congrArg (fun x => l ⬝ᵥ x) hr
    change l ⬝ᵥ (r + (t:ℤ) • (A *ᵥ r)) = l ⬝ᵥ (D • e) at h
    rw [dotProduct_add,dotProduct_smul,dotProduct_mulVec l A r,hl,zero_dotProduct,smul_zero,
      add_zero,dotProduct_smul,he,smul_eq_mul,mul_one] at h
    exact h
  have lift (i : I) (x y : I → ℤ) (h : x + (t:ℤ) • (A *ᵥ x) = D • y) :
      (R i *ᵥ x) + (t:ℤ) • (A *ᵥ (R i *ᵥ x)) = D • (R i *ᵥ y) := by
    rw [mulVec_mulVec,hR,← mulVec_mulVec,← mulVec_smul,← mulVec_add,h,mulVec_smul]
  refine ⟨r,hr,fun j k => ?_⟩
  dsimp only
  constructor
  · rw [dotProduct_mulVec,hf,dotProduct_mulVec,hf,hp]
  exact lift j _ _ (lift k _ _ hr)

/-- The progression forces all required coprimalities, including
coprimality with an independent prescribed period. -/
theorem deformation_progression {m b L : ℕ} {c : ℤ}
    (hm : 2 ≤ m) (hb : 0 < b) (hL : 0 < L) (hc : c ≠ 0) :
    ∃ K : ℕ, 0 < K ∧ ∀ (t : ℕ) (D : ℤ), K ∣ t → (t:ℤ) ∣ D - 1 →
      D ≠ 0 ∧ (m:ℤ) ∣ (t:ℤ) ∧ IsCoprime c D ∧ IsCoprime (t:ℤ) D ∧
        IsCoprime ((m:ℤ)*b) D ∧ Nat.Coprime D.natAbs L := by
  refine ⟨m*b*L*c.natAbs, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hb) hL)
    (Int.natAbs_pos.mpr hc), ?_⟩
  intro t D ht hd
  have hmbL : m*b*L ∣ t := (dvd_mul_right _ _).trans ht
  have hmb : m*b ∣ t := (dvd_mul_right _ _).trans hmbL
  have hmt : (m:ℤ) ∣ t := Int.natCast_dvd_natCast.mpr ((dvd_mul_right _ _).trans hmb)
  have hLt : (L:ℤ) ∣ t := Int.natCast_dvd_natCast.mpr ((dvd_mul_left _ _).trans hmbL)
  have hct : c ∣ (t:ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using (dvd_mul_left c.natAbs (m*b*L)).trans ht
  have hD : D ≠ 0 := by
    intro hz
    have hone : m ∣ 1 := by
      simpa [hz] using Int.natAbs_dvd_natAbs.mpr (hmt.trans hd)
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega : 1 < m) hone
  have hcop : IsCoprime (t:ℤ) D := by
    obtain ⟨a,ha⟩ := hd
    refine ⟨-a,1,?_⟩
    rw [neg_mul,mul_comm a,← ha,one_mul]
    omega
  refine ⟨hD,hmt,hcop.of_isCoprime_of_dvd_left hct,hcop,
    hcop.of_isCoprime_of_dvd_left ?_,?_⟩
  · rw [← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr hmb
  · simpa using Int.isCoprime_iff_nat_coprime.mp (hcop.of_isCoprime_of_dvd_left hLt).symm

end TongWorld.ArithmeticCuts
