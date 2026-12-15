import TongWorld.RecordSpan
import Mathlib.Data.ZMod.Basic

/-! # Integer weights for deformed translation matrices -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]

private def orbitRows (e : I ≃ Fin (Fintype.card I)) (A : Matrix I I ℤ) :
    Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℤ :=
  Matrix.of fun k j => (A ^ k.val) 0 (e.symm j)

/-- Integral spanning after multiplication by a common nonzero integer
forces the original orbit determinant to be nonzero. -/
private theorem orbitRows_det (e : I ≃ Fin (Fintype.card I)) (w : I → ℤ)
    (hw : Function.Injective (recordEigen w)) :
    (orbitRows e (recordMatrix w)).det ≠ 0 := by
  obtain ⟨c,hc,h⟩ := orbit_spans w hw
  choose v hv using h
  let V := Matrix.of fun i k => v (e.symm i) k
  have he : V * orbitRows e (recordMatrix w) = c • (1 : Matrix _ _ ℤ) := by
    ext i j
    simp only [Matrix.mul_apply,V,Matrix.of_apply,orbitRows,hv,e.symm.injective.eq_iff,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
    simp only [eq_comm]
  intro hz
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_smul,Matrix.det_one,mul_one] at hh
  exact pow_ne_zero _ hc hh.symm

/-- The determinant of the orbit matrix respects entrywise congruences. -/
private theorem orbitRows_map (e : I ≃ Fin (Fintype.card I)) {P : ℕ} (A B : Matrix I I ℤ)
    (h : (Int.castRingHom (ZMod P)).mapMatrix A = (Int.castRingHom (ZMod P)).mapMatrix B) :
    ((orbitRows e A).det : ZMod P) = ((orbitRows e B).det : ZMod P) := by
  let φ := Int.castRingHom (ZMod P)
  change φ (orbitRows e A).det = φ (orbitRows e B).det
  rw [RingHom.map_det,RingHom.map_det]
  congr 1
  ext i j
  change φ.mapMatrix (A ^ i.val) 0 (e.symm j) = φ.mapMatrix (B ^ i.val) 0 (e.symm j)
  rw [map_pow,map_pow,h]

private theorem orbitRows_spans (e : I ≃ Fin (Fintype.card I)) (A : Matrix I I ℤ)
    (hn : (orbitRows e A).det ≠ 0) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ g : I, ∃ v : Fin (Fintype.card I) → ℤ, ∀ j : I,
      (∑ k : Fin (Fintype.card I), v k * (A ^ k.val) 0 j) = if j = g then c else 0 := by
  let B := orbitRows e A
  refine ⟨B.det,hn,fun g => ⟨fun k => B.adjugate (e g) k,fun j => ?_⟩⟩
  have he := congrArg (fun U : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℤ =>
    U (e g) (e j)) (Matrix.adjugate_mul B)
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    e.injective.eq_iff,mul_ite,mul_one,mul_zero] at he
  simpa only [B,orbitRows,Matrix.of_apply,e.symm_apply_apply,eq_comm] using he

/-- A suitable auxiliary modulus preserves the cyclic row orbit of the
undeformed convolution matrix. The same zero-sum weights kill every
common left or right fixed vector. -/
theorem deformed_weights (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m L : ℕ} (hm : 2 ≤ m) (hL : 0 < L) :
    ∃ P : ℕ, 0 < P ∧ Nat.Coprime P (m*L) ∧ ∀ R : I → Matrix I I ℤ,
      (∀ i j, R i * R j = R j * R i) →
      (∀ i, R i *ᵥ (fun _ => (1:ℤ)) = (fun _ => (1:ℤ))) →
      (∀ i j k, (R i j k:ZMod P) = if j+i=k then 1 else 0) →
      ∃ A : Matrix I I ℤ, (∀ i, A * R i = R i * A) ∧ A *ᵥ (fun _ => (1:ℤ)) = 0 ∧
        (∀ l : I → ℤ, (∀ i, l ᵥ* R i = l) → l ᵥ* A = 0) ∧
        ∃ c : ℤ, c ≠ 0 ∧ ∀ g : I, ∃ v : Fin (Fintype.card I) → ℤ, ∀ j : I,
          (∑ k : Fin (Fintype.card I), v k * (A^k.val) 0 j) = if j = g then c else 0 := by
  obtain ⟨w,hw,hs⟩ := separating_weights I 0
  have hsum : ∑ i, w i = 0 := by
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℂ))
    simpa [recordEigen] using hs
  let e := Fintype.equivFin I
  let D := (orbitRows e (recordMatrix w)).det
  have hD : D ≠ 0 := orbitRows_det e w hw
  let P := D.natAbs * (m*L) + 1
  have hP : D.natAbs < P := Nat.lt_succ_of_le
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega : 0 < m) hL))
  refine ⟨P,Nat.zero_lt_of_lt hP,((Nat.coprime_mul_right_add_right _ _ _).mpr
    (Nat.coprime_one_right _)).symm,?_⟩
  intro R hc ho hr
  let A := ∑ i, w i • R i
  have hfixed (f : Matrix I I ℤ →+ I → ℤ) (v : I → ℤ) (hf : ∀ i, f (R i) = v) :
      f A = 0 := by
    simp only [A,map_sum,map_zsmul,hf,← Finset.sum_smul,hsum,zero_smul]
  refine ⟨A,?_,?_,?_,?_⟩
  · intro j
    simp only [A,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (hc i j)
  · exact hfixed (mulVec.addMonoidHomLeft (fun _ => 1)) _ ho
  · intro l hl
    let f : Matrix I I ℤ →+ I → ℤ :=
      { toFun := vecMul l
        map_zero' := Matrix.vecMul_zero l
        map_add' := fun X Y => Matrix.vecMul_add X Y l }
    exact hfixed f l hl
  · apply orbitRows_spans e
    have ha : (Int.castRingHom (ZMod P)).mapMatrix A =
        (Int.castRingHom (ZMod P)).mapMatrix (recordMatrix w) := by
      ext j k
      change (A j k : ZMod P) = (w (k-j) : ZMod P)
      simp only [A,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,hr,
        mul_ite,mul_one,mul_zero,← eq_sub_iff_add_eq']
      simp
    intro hzero
    have hmod := orbitRows_map e A _ ha
    rw [hzero,Int.cast_zero] at hmod
    have hd : (P:ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd D P).mp hmod.symm
    apply Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hD) hP
    simpa using Int.natAbs_dvd_natAbs.mpr hd

end TongWorld.ArithmeticCuts
