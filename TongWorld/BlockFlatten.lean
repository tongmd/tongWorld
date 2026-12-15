import TongWorld.FlatCut

/-! # Two low-rank flattenings of a small-error modular lift -/

namespace TongWorld.ArithmeticCuts

open Matrix

private theorem block_flat_ranks {I : Type*} [Fintype I] [DecidableEq I]
    {p R d L : ℕ} [Fact p.Prime] {ε : ℝ}
    (hd : 0 < d) (hl : L < Fintype.card I)
    (a b c : Fin R → I → ℝ) (A H F : I → I → I → ℤ) (E : I → I → I → ℝ)
    (ha : ∀ i j k, ∑ l, a l i * b l j * c l k = (A i j k : ℝ)/d)
    (hf : ∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k)
    (he : ∀ i j k, (F i j k : ℝ) = (d:ℝ)*E i j k)
    (hE : (∑ i, ∑ j, ∑ k, E i j k ^ 2) ≤ ε^2 * (Fintype.card I:ℝ)^2)
    (hlt : (d:ℝ)^R * ((Fintype.card I:ℝ) * |ε|)^(L+1) < 1) :
    (Matrix.of fun i (x : I × I) => (A i x.1 x.2 : ZMod p)).rank ≤ R ∧
    (Matrix.of fun i (x : I × I) => (F i x.1 x.2 : ZMod p)).rank ≤ L := by
  let U := Matrix.of fun i (x : I × I) => A i x.1 x.2
  let V := Matrix.of fun i (x : I × I) => F i x.1 x.2
  have hr : (U.map (Int.castRingHom ℝ)).rank ≤ R := flat_cp_rank hd a b c A ha
  refine ⟨(flat_rank_mod (p := p) Fact.out U).trans hr, ?_⟩
  by_contra! hbig
  obtain ⟨r,t,hdet⟩ := flat_minor_of_le (V.map (Int.castRingHom (ZMod p)))
    (show L+1 ≤ _ from hbig)
  let H' := Matrix.of fun i j => H (r i) (t j).1 (t j).2
  have hsub : V.submatrix r t = (d:ℤ) • H' - U.submatrix r t := by
    ext i j
    exact hf (r i) (t j).1 (t j).2
  have hsize : 0 ≤ (Fintype.card I : ℝ) * |ε| :=
    mul_nonneg (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hl)).le (abs_nonneg _)
  have hzero : (V.submatrix r t).det = 0 := by
    refine flat_singular hd hsize _ _ _ hsub
      ((rank_selection_le (U.map (Int.castRingHom ℝ)) r t).trans hr) ?_
      (by simpa only [Fintype.card_fin] using hlt)
    exact flat_column_bound r t _ E (fun i j => he (r i) (t j).1 (t j).2) hE
  apply hdet
  change ((Int.castRingHom (ZMod p)).mapMatrix (V.submatrix r t)).det = 0
  rw [← RingHom.map_det, hzero, map_zero]

/-- The cleared error is an integer tensor even if individual products
cannot be cleared. -/
theorem block_error_identity {d m : ℕ} {x y : ℤ} {e : ℝ} {P : Prop} [Decidable P]
    (hd : 0 < d) (h : (x:ℝ)/d + (m:ℝ)*y + e = if P then 1 else 0) :
    (((d:ℤ)*((if P then 1 else 0) - (m:ℤ)*y) - x : ℤ):ℝ) = (d:ℝ)*e := by
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,apply_ite Int.cast,
    Int.cast_one,Int.cast_zero]
  rw [← h]
  field_simp
  ring

/-- The same integral numerator and residual control both input flattenings. -/
theorem block_flatten {p n m R d L : ℕ} [Fact p.Prime] [NeZero n] {ε : ℝ}
    (hm : p ∣ m) (hl : L < n)
    (hf : MultiFeasible (fun i j : ZMod n => i+j) m R d ε)
    (hlt : (d:ℝ)^R * ((n:ℝ) * |ε|)^(L+1) < 1) :
    ∃ A B : ZMod n → ZMod n → ZMod n → ZMod p,
      (∀ i j k, A i j k + B i j k = (d:ZMod p)*(if i+j=k then 1 else 0)) ∧
      (Matrix.of fun i (jk : ZMod n × ZMod n) => A i jk.1 jk.2).rank ≤ R ∧
      (Matrix.of fun i (jk : ZMod n × ZMod n) => B i jk.1 jk.2).rank ≤ L ∧
      (Matrix.of fun j (ik : ZMod n × ZMod n) => A ik.1 j ik.2).rank ≤ R ∧
      (Matrix.of fun j (ik : ZMod n × ZMod n) => B ik.1 j ik.2).rank ≤ L := by
  obtain ⟨hd,a,b,c,A,G,E,ha,h,hE⟩ := hf
  let H (i j k : ZMod n) : ℤ := (if i+j=k then 1 else 0) - (m:ℤ)*G i j k
  let F (i j k : ZMod n) := (d:ℤ)*H i j k - A i j k
  have he (i j k : ZMod n) : (F i j k : ℝ) = (d:ℝ)*E i j k := by
    exact block_error_identity (P:=i+j=k) hd ((congrArg (fun z => z+(m:ℝ)*G i j k+E i j k)
      (ha i j k).symm).trans (h i j k))
  rw [← ZMod.card n] at hl hlt
  obtain ⟨h₁,h₂⟩ := block_flat_ranks (p := p) hd hl a b c A H F E ha (fun _ _ _ => rfl)
    he hE hlt
  refine ⟨fun i j k => A i j k, fun i j k => F i j k, ?_, h₁, h₂, ?_⟩
  · intro i j k
    have hm0 : (m:ZMod p) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd m p).mpr hm
    simp only [F,H,Int.cast_sub,Int.cast_mul,Int.cast_natCast,hm0,zero_mul,sub_zero,
      apply_ite Int.cast,Int.cast_one,Int.cast_zero,add_sub_cancel]
  · refine block_flat_ranks hd hl b a c (fun j i => A i j) (fun j i => H i j)
      (fun j i => F i j) (fun j i => E i j) ?_ (fun _ _ _ => rfl) (fun j i => he i j) ?_ hlt
    · intro j i k
      simpa only [mul_comm (a _ i) (b _ j)] using ha i j k
    · rw [Finset.sum_comm]
      exact hE

end TongWorld.ArithmeticCuts
