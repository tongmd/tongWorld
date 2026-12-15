import TongWorld.SevenCompanion

/-! # Exact integral lifts of the complementary recurrences -/

namespace TongWorld.ArithmeticCuts

private def oQuadLift (c : ℤ) (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => x 0
  | 1 => x 1
  | k+2 => c*oQuadLift c x (k+1) - oQuadLift c x k

theorem odd_quad_lift {m : ℕ} (c : ℤ) (x : ℕ → ℤ) (h : ∀ k, (m:ℤ) ∣ seqQuad c x k) :
    ∃ y : ℕ → ℤ, (∀ k, seqQuad c y k = 0) ∧ ∀ k, (m:ℤ) ∣ x k - y k := by
  let z := oQuadLift c x
  have hz (k : ℕ) : seqQuad c z k = 0 := by
    unfold seqQuad z
    rw [oQuadLift.eq_3]
    ring
  refine ⟨z,hz,fun k => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 => simp only [z,oQuadLift]
    | k+2 =>
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h k)
      have he := congrArg (Int.cast : ℤ → ZMod m) (hz k)
      simp only [seqQuad,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_zero,ih k (by omega),
        ih (k+1) (by omega)] at hh he
      linear_combination hh - he

private def oCubeLift (c : ℤ) (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | k+3 => (c+1)*oCubeLift c x (k+2) - (c+1)*oCubeLift c x (k+1) + oCubeLift c x k

theorem odd_cube_lift {m : ℕ} (c : ℤ) (x : ℕ → ℤ) (h : ∀ k, (m:ℤ) ∣ seqCube c x k) :
    ∃ y : ℕ → ℤ, (∀ k, seqCube c y k = 0) ∧ ∀ k, (m:ℤ) ∣ x k - y (k+1) := by
  let z := oCubeLift c x
  have hz (k : ℕ) : seqCube c z k = 0 := by
    unfold seqCube z
    rw [oCubeLift.eq_4]
    ring
  let y (k : ℕ) := z (k+2) - (c+1)*z (k+1) + (c+1)*z k
  have hy (k : ℕ) : y (k+1) = z k := by
    have hh := hz k
    simp only [y,seqCube,Nat.add_assoc,Nat.reduceAdd] at hh ⊢
    linear_combination hh
  refine ⟨y,fun k => ?_,fun k => ?_⟩
  · simp only [seqCube,show k+3=k+2+1 from rfl,show k+2=k+1+1 from rfl,hy]
    unfold y
    ring
  rw [hy]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 => simp only [z,oCubeLift]
    | k+3 =>
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h k)
      have he := congrArg (Int.cast : ℤ → ZMod m) (hz k)
      simp only [seqCube,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_zero,ih k (by omega),
        ih (k+1) (by omega),ih (k+2) (by omega)] at hh he
      linear_combination hh - he

end TongWorld.ArithmeticCuts
