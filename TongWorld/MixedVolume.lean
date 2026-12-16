import TongWorld.MixedRank
import TongWorld.MixedChain
import TongWorld.PolyVolume

/-! # Integral volume tests for the three contractions on different axes -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

def EitherDetected {n : ℕ} {K : Type*} [Field K] (m : ℕ) (T : Table n K) : Prop :=
  PolyDetected m T ∨ MixedDetected m T

theorem EitherDetected.unscale {n : ℕ} {K : Type*} [Field K] {m : ℕ} {T : Table n K} {u : K}
    (h : EitherDetected m (u • T)) : EitherDetected m T := by
  rcases h with h|h
  · exact .inl (PolyDetected.unscale h)
  obtain ⟨X,Y,Z,s,U,V,hd⟩ := h
  let X' := fun i j => u * X i j
  refine .inr ⟨X',Y,Z,s,U,V,?_⟩
  have he : (fun i j k => eval3 T (X' i) (Y j) (Z k)) =
      (fun i j k => eval3 (u • T) (X i) (Y j) (Z k)) := by
    funext i j k
    simp only [eval3,X',Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rwa [he]

variable {m n R d : ℕ} {A F H : Table n ℤ} {δ : ℝ}

private theorem mixed_cast (K : Type*) [CommRing K] (s : Fin 3 → Fin n) (u v : Arm n m)
    (T : Table n ℤ) :
    (Int.castRingHom K).mapMatrix (mixedTest s T u v) =
      mixedTest s (fun i j k => (T i j k:K)) u v := by
  ext i j
  change (mixedTest s T u v i j:K) = _
  simp [mixedTest,mixedCut,apply_ite Int.cast]

private theorem mixed_cost (ha : CP R A) (s : Fin 3 → Fin n) (u v : Arm n m) :
    ((Int.castRingHom ℝ).mapMatrix (mixedTest s A u v)).rank ≤ 2*R := by
  obtain ⟨a,b,c,h⟩ := ha
  rw [mixed_cast]
  exact mixed_test_rank _ _ _ _ a b c h

private theorem mixed_zero (hd : 0 < d) (hδ : 0 ≤ δ) (hm : 0 < m)
    (ha : CP R A) (hf : Grid d δ A H F)
    (s : Fin 3 → Fin n) (u v : Arm n m)
    (hlt : (d:ℝ)^R * (((2*m:ℕ):ℝ)*δ)^m < 1) : (mixedTest s F u v).det = 0 := by
  have hsize : Fintype.card (Fin m ⊕ Fin m) = 2*m := by simp [two_mul]
  apply singular_grid_sqrt (by omega) hd hδ (mixedTest s F u v) (mixedTest s H u v) (mixedTest s A u v)
    _ (mixed_cost ha s u v)
  · intro i j
    have hz : 0 ≤ (d:ℝ)*δ := by positivity
    simp only [mixedTest,of_apply,mixedCut]
    split_ifs <;> simp [hz,hf.2]
  · have hs : Real.sqrt (Fintype.card (Fin m ⊕ Fin m)) ≤ (Fintype.card (Fin m ⊕ Fin m):ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀
        (by exact_mod_cast (show 1 ≤ Fintype.card (Fin m ⊕ Fin m) by omega)) (by decide)⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hs hδ) _) (by positivity)) ?_
    rw [hsize,Nat.mul_comm 2 m,Nat.mul_comm 2 R,pow_mul,pow_mul,← mul_pow]
    rw [Nat.mul_comm m 2]
    exact pow_lt_one₀ (by positivity) hlt (by decide)
  · ext i j
    change mixedTest s F u v i j = (d:ℤ)*mixedTest s H u v i j - mixedTest s A u v i j
    simp only [mixedTest,of_apply,mixedCut,hf.1]
    split_ifs <;> ring

variable {p : ℕ} [Fact p.Prime]

private theorem mixed_lift (h : MixedDetected m (reduce p F)) :
    ∃ (X Y Z : Fin n → Fin n → ZMod p) (s : Fin 3 → Fin n) (u v : Arm n m),
      (mixedTest s (modeChange F (liftRows X) (liftRows Y) (liftRows Z)) u v).det ≠ 0 := by
  obtain ⟨X,Y,Z,s,u,v,he⟩ := h
  refine ⟨X,Y,Z,s,u,v,fun hh => he ?_⟩
  have hc : (fun i j k => eval3 (reduce p F) (X i) (Y j) (Z k)) =
      (fun i j k => (modeChange F (liftRows X) (liftRows Y) (liftRows Z) i j k:ZMod p)) := by
    funext i j k
    simp [eval3,reduce,modeChange,liftRows,ZMod.natCast_zmod_val]
  rw [hc,← mixed_cast,← RingHom.map_det,hh,map_zero]

theorem no_cp_mixed (ha : CP R A) (hm : R < m) : ¬ MixedDetected m (reduce p A) := by
  intro h
  obtain ⟨X,Y,Z,s,u,v,he⟩ := mixed_lift h
  let W := mixedTest s (modeChange A (liftRows X) (liftRows Y) (liftRows Z)) u v
  have hu : IsUnit ((Int.castRingHom ℝ).mapMatrix W) := by
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (by change (W.det:ℝ) ≠ 0; exact_mod_cast he)
  have hsize := Matrix.rank_of_isUnit _ hu
  simp only [Fintype.card_sum,Fintype.card_fin] at hsize
  have hle : ((Int.castRingHom ℝ).mapMatrix W).rank ≤ 2*R := mixed_cost (ha.modes _ _ _) _ _ _
  omega

omit [Fact p.Prime] in
private theorem mixed_grid {C : ℝ} (hδ : 0 ≤ δ) (hc : Uniform n p C) (hf : Grid d δ A H F)
    (X Y Z : Fin n → Fin n → ZMod p) :
    Grid d (C*δ) (modeChange A (liftRows X) (liftRows Y) (liftRows Z))
      (modeChange H (liftRows X) (liftRows Y) (liftRows Z))
      (modeChange F (liftRows X) (liftRows Y) (liftRows Z)) := by
  refine ⟨fun i j k => ?_,fun i j k => ?_⟩
  · rw [← koszul_mode_residual]
    exact congrArg (fun W => modeChange W (liftRows X) (liftRows Y) (liftRows Z) i j k)
      (funext fun x => funext fun y => funext fun z => hf.1 x y z)
  · exact (hc X Y Z F _ (by positivity) hf.2 i j k).trans_eq (by ring)

theorem no_error_mixed {C : ℝ} (hm : 0 < m) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hc : Uniform n p C) (ha : CP R A) (hf : Grid d δ A H F)
    (hlt : (d:ℝ)^R * (((2*m:ℕ):ℝ)*(C*δ))^m < 1) : ¬ MixedDetected m (reduce p F) := by
  intro h
  obtain ⟨X,Y,Z,s,u,v,he⟩ := mixed_lift h
  exact he (mixed_zero hd (by positivity) hm (ha.modes _ _ _) (mixed_grid hδ hc hf X Y Z) s u v hlt)

end TongWorld.ArithmeticCuts.TriCut
