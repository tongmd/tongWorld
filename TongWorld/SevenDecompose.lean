import TongWorld.SevenOps

/-! # Integral complementary sequences for a cubic and a quartic -/

namespace TongWorld.ArithmeticCuts

open Matrix

/-- Vary the constant coefficient along an arithmetic progression. Only
finitely many choices make the shifted matrix singular. -/
private theorem seven_shift_det {m : ℕ} (hm : 2 ≤ m) (c : ℤ) (A : Matrix (Fin 4) (Fin 4) ℤ) :
    ∃ c' : ℤ, (m:ℤ) ∣ c'-c ∧ (c' • (1 : Matrix (Fin 4) (Fin 4) ℤ) - A).det ≠ 0 := by
  have hinj : Function.Injective (fun t : ℤ => c + (m:ℤ)*t) :=
    fun _ _ h => mul_left_cancel₀ (by omega : (m:ℤ) ≠ 0) (add_left_cancel h)
  obtain ⟨t,ht⟩ : ∃ t : ℤ, ¬ A.charpoly.IsRoot (c + (m:ℤ)*t) := by
    by_contra! h
    apply Set.infinite_range_of_injective hinj
    exact (Polynomial.finite_setOf_isRoot A.charpoly_monic.ne_zero).subset
      (by rintro x ⟨t,rfl⟩; exact h t)
  let c' := c + (m:ℤ)*t
  refine ⟨c',⟨t,by unfold c'; ring⟩,?_⟩
  have he : (Polynomial.evalRingHom c').mapMatrix A.charmatrix = c' • 1 - A := by
    ext i j
    change Polynomial.eval c' (A.charmatrix i j) = _
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne _ _ _ h,h]
  rw [← he,← RingHom.map_det]
  exact ht

/-- Multiplying twice by the determinant clears denominators and
makes the scale positive independently of the determinant sign. -/
private theorem seven_clear (A : Matrix (Fin 4) (Fin 4) ℤ) (ha : A.det ≠ 0)
    (y : Fin 4 → ℤ) :
    ∃ (d : ℕ) (t : Fin 4 → ℤ), 0 < d ∧ A *ᵥ t = (d:ℤ) • y := by
  refine ⟨A.det.natAbs^2,A.det • (A.adjugate *ᵥ y),pow_pos (Int.natAbs_pos.mpr ha) _,?_⟩
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec,smul_smul,Nat.cast_pow,Int.natCast_natAbs,sq_abs,sq]

private def seven_qseq (u v w z : ℤ) (j : Fin 4) : ℕ → ℤ
  | 0 => if 0 = j then 1 else 0
  | 1 => if 1 = j then 1 else 0
  | 2 => if 2 = j then 1 else 0
  | 3 => if 3 = j then 1 else 0
  | k+4 => -(u*seven_qseq u v w z j (k+3) + v*seven_qseq u v w z j (k+2) +
      w*seven_qseq u v w z j (k+1) + z*seven_qseq u v w z j k)

private theorem seven_qseq_start (u v w z : ℤ) (i j : Fin 4) :
    seven_qseq u v w z j i.val = if i = j then 1 else 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [seven_qseq]

private theorem seven_qseq_zero (u v w z : ℤ) (j : Fin 4) (k : ℕ) :
    sevenQ u v w z (seven_qseq u v w z j) k = 0 := by
  rw [sevenQ,seven_qseq.eq_5]
  ring

private theorem seven_qseq_solve {m : ℕ} (hm : 2 ≤ m) (a b c u v w z : ℤ) (x : ℕ → ℤ) :
    ∃ (c' : ℤ) (d : ℕ) (f : ℕ → ℤ), (m:ℤ) ∣ c'-c ∧ 0 < d ∧
      (∀ k, sevenQ u v w z f k = 0) ∧
      ∀ k, k < 4 → sevenC a b c' f k = (d:ℤ)*sevenC a b c' x k := by
  let F := seven_qseq u v w z
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => -sevenC a b 0 (F j) i.val
  obtain ⟨c',hc',hn⟩ := seven_shift_det hm c A
  let T := c' • (1 : Matrix (Fin 4) (Fin 4) ℤ) - A
  have hT (i j : Fin 4) : T i j = sevenC a b c' (F j) i.val := by
    simp only [T,A,F,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      Matrix.of_apply,sevenC,seven_qseq_start]
    ring
  obtain ⟨d,t,hd,ht⟩ := seven_clear T hn (fun i => sevenC a b c' x i.val)
  let f := fun k => ∑ j, F j k * t j
  refine ⟨c',d,f,hc',hd,?_,?_⟩
  · intro k
    calc
      _ = ∑ j, sevenQ u v w z (F j) k * t j := by
        simp only [sevenQ,f,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp only [F,seven_qseq_zero,zero_mul,Finset.sum_const_zero]
  · intro k hk
    have hi := congrFun ht ⟨k,hk⟩
    change (∑ j, T ⟨k,hk⟩ j * t j) = (d:ℤ)*sevenC a b c' x k at hi
    refine Eq.trans ?_ hi
    simp only [sevenC,f,Finset.mul_sum,← Finset.sum_add_distrib,hT]
    exact Finset.sum_congr rfl fun _ _ => by ring

private def seven_cseq (a b c : ℤ) (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => r 0
  | 1 => r 1
  | 2 => r 2
  | k+3 => -(a*seven_cseq a b c r (k+2) + b*seven_cseq a b c r (k+1) + c*seven_cseq a b c r k)

private theorem seven_qprop {M : ℕ} (u v w z : ℤ) (r : ℕ → ℤ)
    (h0 : ∀ k, k < 4 → r k = 0)
    (hq : ∀ k, (M:ℤ) ∣ sevenQ u v w z r k) :
    ∀ k, (M:ℤ) ∣ r k := by
  intro k
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 4
    · rw [h0 k hk,Int.cast_zero]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hk)
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr (hq l)
    simpa only [sevenQ,Int.cast_add,Int.cast_mul,ih l (by omega),ih (l+1) (by omega),
      ih (l+2) (by omega),ih (l+3) (by omega),mul_zero,add_zero] using hh

private theorem seven_cprop {M : ℕ} (a b c : ℤ) (r : ℕ → ℤ)
    (hc : ∀ k, (M:ℤ) ∣ sevenC a b c r k) :
    ∃ s : ℕ → ℤ, (∀ k, sevenC a b c s k = 0) ∧ ∀ k, (M:ℤ) ∣ r k - s k := by
  let s := seven_cseq a b c r
  have hs (k : ℕ) : sevenC a b c s k = 0 := by
    unfold s
    rw [sevenC,seven_cseq.eq_4]
    ring
  refine ⟨s,hs,?_⟩
  intro k
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 => simp only [s,seven_cseq]
    | k+3 =>
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr (hc k)
      have he := congrArg (Int.cast : ℤ → ZMod M) (hs k)
      simp only [sevenC,Int.cast_add,Int.cast_mul,Int.cast_zero,ih k (by omega),
        ih (k+1) (by omega),ih (k+2) (by omega)] at hh he
      linear_combination hh - he

/-- After changing only the cubic constant coefficient modulo m, the
periodic spike splits on a common grid into two exact integer recurrences. -/
theorem seven_decompose {m : ℕ} (hm : 2 ≤ m) (a b c u v w z : ℤ)
    (h : ∀ k, (m:ℤ) ∣ sevenC a b c (sevenQ u v w z (cycleSpike 7)) k) :
    ∃ (c' : ℤ) (d₀ : ℕ) (s f : ℕ → ℤ), 0 < d₀ ∧ (∀ k, sevenC a b c' s k = 0) ∧
      (∀ k, sevenQ u v w z f k = 0) ∧ ∀ k, ((m*d₀:ℕ):ℤ) ∣ (d₀:ℤ)*cycleSpike 7 k - s k - f k := by
  let δ := cycleSpike 7
  obtain ⟨c',d,f,hc,hd,hf,hinit⟩ := seven_qseq_solve hm a b c u v w z δ
  have h' (k : ℕ) : (m:ℤ) ∣ sevenC a b c' (sevenQ u v w z δ) k := by
    have ht := dvd_add (h k) (dvd_mul_of_dvd_left hc (sevenQ u v w z δ k))
    convert ht using 1
    unfold sevenC δ
    ring
  let r := fun k => (d:ℤ)*δ k - f k
  have hc' : ∀ k, ((m*d:ℕ):ℤ) ∣ sevenC a b c' r k := by
    refine seven_qprop u v w z _ ?_ ?_
    · intro k hk
      have hh := hinit k hk
      unfold sevenC at hh ⊢
      unfold r
      linear_combination -hh
    · intro k
      have he : sevenQ u v w z (sevenC a b c' r) k =
          (d:ℤ)*sevenC a b c' (sevenQ u v w z δ) k := by
        simp only [r,sevenQ,sevenC,Nat.add_assoc,Nat.reduceAdd] at hf ⊢
        linear_combination -hf (k+3) - a*hf (k+2) - b*hf (k+1) - c'*hf k
      rw [he,Nat.cast_mul,mul_comm (m:ℤ)]
      exact mul_dvd_mul_left _ (h' k)
  obtain ⟨s,hs,hr⟩ := seven_cprop a b c' r hc'
  refine ⟨c',d,s,f,hd,hs,hf,fun k => ?_⟩
  rw [sub_right_comm]
  exact hr k

end TongWorld.ArithmeticCuts
