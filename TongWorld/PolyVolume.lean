import TongWorld.PolySample

/-! # Uniform bounds from one polynomial witness per residue tensor -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Polynomial

variable {n m R d p : ℕ} [Fact p.Prime] {A H F : Table n ℤ} {δ C : ℝ}

private def Sample (m : ℕ) (C : ℝ) (F : Table n ℤ) : Prop :=
  ∃ (U V W : Rows n ℤ) (s : Fin 3 → Fin n) (u v : Arm n m),
    (test s (modeChange F U V W) u v).det ≠ 0 ∧
    ∀ e : ℝ, 0 ≤ e → (∀ i j k, |(F i j k:ℝ)| ≤ e) →
      ∀ i j k, |(modeChange F U V W i j k:ℝ)| ≤ C*e

private theorem fixed_bound {B : Table n (ZMod p)} (hb : PolyDetected m B) :
    ∃ C : ℝ, ∀ F, reduce p F = B → Sample m C F := by
  obtain ⟨U,V,W,s,u,v,he⟩ := poly_lift hb
  obtain ⟨r,hr⟩ := poly_sample (m:=m) U V W
  let atInt (t : Fin (r+1)) := push (n:=n) (evalRingHom (t.val:ℤ))
  choose bound _ hbound using fun t : Fin (r+1) =>
    koszul_error_constant (atInt t U) (atInt t V) (atInt t W)
  obtain ⟨C,hC⟩ := (Set.finite_range bound).bddAbove
  refine ⟨C,fun F hF => ?_⟩
  obtain ⟨t,ht⟩ := hr F s u v (he _ hF)
  refine ⟨atInt t U,atInt t V,atInt t W,s,u,v,ht,fun e he' hf i j k => ?_⟩
  exact (hbound t F e he' hf i j k).trans
    (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self t)) he')

def PolyBound (n p m : ℕ) [Fact p.Prime] (C : ℝ) : Prop :=
  ∀ F : Table n ℤ, PolyDetected m (reduce p F) → Sample m C F

/-- Although the polynomial degrees are unrestricted, there are only
finitely many residue tensors. The witnesses and sampling grids can
therefore be chosen from a fixed finite collection. -/
theorem poly_bound (n p m : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 1 ≤ C ∧ PolyBound n p m C := by
  classical
  choose bound hbound using fun B : {B : Table n (ZMod p) // PolyDetected m B} =>
    fixed_bound B.property
  obtain ⟨C,hC⟩ := (Set.finite_range bound).bddAbove
  refine ⟨max 1 C,le_max_left _ _,fun F h => ?_⟩
  let B : {B : Table n (ZMod p) // PolyDetected m B} := ⟨reduce p F,h⟩
  obtain ⟨U,V,W,s,u,v,he,hf⟩ := hbound B F rfl
  refine ⟨U,V,W,s,u,v,he,fun e he' hg i j k => ?_⟩
  exact (hf e he' hg i j k).trans
    (mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self B)).trans (le_max_right _ _)) he')

theorem no_cp_poly (ha : CP R A) (hm : R < m) : ¬ PolyDetected m (reduce p A) := by
  intro h
  obtain ⟨_,hf⟩ := fixed_bound h
  obtain ⟨U,V,W,s,u,v,he,_⟩ := hf A rfl
  let P := test s (modeChange A U V W) u v
  have hu : IsUnit ((Int.castRingHom ℝ).mapMatrix P) := by
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (by change (P.det:ℝ) ≠ 0; exact_mod_cast he)
  have hsize := Matrix.rank_of_isUnit _ hu
  simp only [Fintype.card_sum,Fintype.card_fin] at hsize
  have hle : ((Int.castRingHom ℝ).mapMatrix P).rank ≤ 2*R := test_cost (ha.modes _ _ _) _ _ _
  omega

theorem no_error_poly (hm : 0 < m) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hc : PolyBound n p m C) (ha : CP R A) (hf : Grid d δ A H F)
    (hlt : (d:ℝ)^R * (((2*m:ℕ):ℝ)*(C*δ))^m < 1) : ¬ PolyDetected m (reduce p F) := by
  intro h
  obtain ⟨U,V,W,s,u,v,he,hf'⟩ := hc F h
  have hg : Grid d (C*δ) (modeChange A U V W) (modeChange H U V W) (modeChange F U V W) := by
    refine ⟨fun i j k => ?_,fun i j k => ?_⟩
    · rw [←koszul_mode_residual]
      exact congrArg (fun T => modeChange T U V W i j k)
        (funext fun x => funext fun y => funext fun z => hf.1 x y z)
    · exact (hf' _ (by positivity) hf.2 i j k).trans_eq (by ring)
  exact he (test_zero hd (by positivity) hm (ha.modes _ _ _) hg s u v hlt)

end TongWorld.ArithmeticCuts.TriCut
