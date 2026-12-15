import TongWorld.BinarySpacing

/-! # Large binary roots supplied by the Pell recurrence -/

namespace TongWorld.ArithmeticCuts

/-- Coordinates of the nth power of 2 + √3. -/
private def pellPair : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => (2*(pellPair n).1 + 3*(pellPair n).2, (pellPair n).1 + 2*(pellPair n).2)

private theorem pellPair_spec (n : ℕ) :
    0 < (pellPair n).1 ∧ n ≤ (pellPair n).2 ∧ (pellPair n).1^2 = 3*(pellPair n).2^2+1 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    obtain ⟨hx,hy,he⟩ := ih
    rw [pellPair]
    dsimp only
    exact ⟨by omega, by omega, by nlinarith only [he]⟩

private def pellResidue (m n : ℕ) : ZMod m × ZMod m :=
  ((pellPair n).1, (pellPair n).2)

/-- The recurrence matrix has determinant one, so any common prefix
of two powers can be cancelled modulo a composite modulus. -/
private theorem pell_cancel (m i j : ℕ)
    (h : pellResidue m (i+j) = pellResidue m i) :
    pellResidue m j = pellResidue m 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    let undo (z : ZMod m × ZMod m) := (2*z.1 - 3*z.2, 2*z.2 - z.1)
    have hundo (n : ℕ) : undo (pellResidue m (n+1)) = pellResidue m n := by
      simp only [undo,pellResidue,pellPair,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      exact Prod.ext (by dsimp; ring) (by dsimp; ring)
    apply ih
    rw [Nat.succ_add] at h
    exact (hundo (i+j)).symm.trans ((congrArg undo h).trans (hundo i))

/-- Sample the recurrence at steps of size k+1. A repeated residue pair
gives a return to (1,0) whose second integer coordinate exceeds k. -/
private theorem pell_return {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ∃ x y : ℕ, k < y ∧ x^2 = 3*y^2+1 ∧ x ≡ 1 [MOD m] ∧ y ≡ 0 [MOD m] := by
  letI : NeZero m := ⟨by omega⟩
  let f (i : ℕ) := pellResidue m (i*(k+1))
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨s,t,hst,he⟩ : ∃ s t, s < t ∧ f t = f s := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,heq.symm⟩
    · exact ⟨j,i,h,heq⟩
  let n := (t-s)*(k+1)
  have hn : k < n := Nat.le_mul_of_pos_left _ (by omega : 0 < t-s)
  have hres : pellResidue m n = pellResidue m 0 := by
    apply pell_cancel m (s*(k+1))
    unfold n
    rw [← add_mul,Nat.add_sub_of_le hst.le]
    exact he
  obtain ⟨_,hy,hxy⟩ := pellPair_spec n
  exact ⟨(pellPair n).1, (pellPair n).2, hn.trans_le hy, hxy,
    (ZMod.natCast_eq_natCast_iff _ _ m).mp (congrArg Prod.fst hres),
    (ZMod.natCast_eq_natCast_iff _ _ m).mp (congrArg Prod.snd hres)⟩

theorem binary_pell_supply {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ∃ x y : ℕ, k < y ∧ x^2 = 3*y^2+1 ∧ x ≡ 1 [MOD m] := by
  obtain ⟨x,y,hy,hxy,hx,_⟩ := pell_return hm k
  exact ⟨x,y,hy,hxy,hx⟩

/-- Multiplication by a fixed Pell unit congruent to (1,0) preserves
the required residue and increases the second coordinate by at most
a fixed factor, since every positive solution has x ≤ 2y. -/
theorem binary_pell_window {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 0 < k →
      ∃ x y : ℕ, k < y ∧ y ≤ C*k ∧ x^2 = 3*y^2+1 ∧ x ≡ 1 [MOD m] := by
  obtain ⟨s,t,ht,hst,hsmod,htmod⟩ := pell_return hm 1
  have hs : 2 ≤ s := by nlinarith
  refine ⟨2*t+s,by omega,fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact ⟨s,t,ht,by omega,hst,hsmod⟩
  | succ k _ ih =>
    obtain ⟨x,y,hy,hu,hxy,hx⟩ := ih
    rcases (show k+1 ≤ y from hy).eq_or_lt with h|h
    · rw [← h] at hxy
      refine ⟨s*x+3*t*(k+1),t*x+s*(k+1),?_,?_,?_,?_⟩
      · have hlt := Nat.mul_le_mul_right (k+1) hs
        omega
      · have hbound : x ≤ 2*(k+1) := by nlinarith only [hxy]
        rw [add_mul, mul_comm 2 t, mul_assoc t]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left t hbound) _
      · simp only [add_sq,mul_pow]
        rw [hxy,hst]
        ring
      · simpa using (hsmod.mul hx).add ((htmod.mul_left 3).mul_right (k+1))
    · exact ⟨x,y,h,hu.trans (Nat.mul_le_mul_left _ (Nat.le_succ k)),hxy,hx⟩

end TongWorld.ArithmeticCuts
