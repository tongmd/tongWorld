import TongWorld.SevenDetect
import TongWorld.TriGrid
import TongWorld.KoszulVolume

/-! # The sixth power of the error on seven labels -/

namespace TongWorld.ArithmeticCuts.TriCut

private theorem unscale {K : Type*} [Field K] {T : Table 7 K} {u : K}
    (h : Detected 6 (u • T)) : Detected 6 T := by
  obtain ⟨X,Y,Z,s,U,V,hd⟩ := h
  let X' := fun i j => u * X i j
  have he : (fun i j k => eval3 T (X' i) (Y j) (Z k)) =
      fun i j k => eval3 (u • T) (X i) (Y j) (Z k) := by
    funext i j k
    unfold eval3
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp only [X',Pi.smul_apply,smul_eq_mul]
    ac_rfl
  exact ⟨X',Y,Z,s,U,V,by rw [he]; exact hd⟩

variable {p d R : ℕ} [Fact p.Prime] {δ : ℝ} {A H F : Table 7 ℤ}

/-- A twelve-row minor is excluded on each side below this threshold. -/
theorem seven_grid {C : ℝ} (hR : R ≤ 5) (hd : 0 < d) (hu : ¬ p ∣ d) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hc : Uniform 7 p C)
    (ha : CP R A) (hf : Grid d δ A H F)
    (ht : ∀ i j k, H i j k ≡ topSum 6 i j k [ZMOD (p:ℤ)]) :
    1 ≤ (d:ℝ)^R * (12*(C*δ))^6 := by
  by_contra! hlt
  have hflat : (d:ℝ)^R * ((6:ℕ)*δ)^6 < 1 := by
    have hle : (6:ℕ)*δ ≤ 12*(C*δ) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hδ
      norm_num
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) hle _) (by positivity)) hlt
  have hvol : (d:ℝ)^R * (((2*6:ℕ):ℝ)*(C*δ))^6 < 1 := by norm_num; exact hlt
  obtain ⟨ha₁,hf₁⟩ := flat_grid (p:=p) (m:=6) (by decide) hd hδ ha hf hflat
  obtain ⟨ha₂,hf₂⟩ := flat_grid (p:=p) (m:=6) (by decide) hd hδ ha.turn hf.turn hflat
  obtain ⟨ha₃,hf₃⟩ := flat_grid (p:=p) (m:=6) (by decide) hd hδ ha.turn.turn hf.turn.turn hflat
  let u := (d:ZMod p)⁻¹
  have hd' : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hu
  have hs : Splits (u • reduce p A) (u • reduce p F) := by
    intro i j k
    have ht' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (ht i j k)
    change (d:ZMod p)⁻¹ * (A i j k:ZMod p) + (d:ZMod p)⁻¹ * (F i j k:ZMod p) = _
    rw [← mul_add,hf.1,Int.cast_sub,Int.cast_mul,Int.cast_natCast,add_sub_cancel,
      inv_mul_cancel_left₀ hd',ht']
    simp only [topSum,apply_ite Int.cast,Int.cast_one,Int.cast_zero]
    exact if_congr (by omega) rfl rfl
  rcases seven_detect hs
    ((koszul_scale u _).trans (ha₁.trans hR)) ((koszul_scale u _).trans (Nat.le_of_lt_succ hf₁))
    ((koszul_scale u _).trans (ha₂.trans hR)) ((koszul_scale u _).trans (Nat.le_of_lt_succ hf₂))
    ((koszul_scale u _).trans (ha₃.trans hR)) ((koszul_scale u _).trans (Nat.le_of_lt_succ hf₃))
      with (h|h|h)|(h|h|h)
  · exact no_cp_minor (m:=6) ha (by omega) (unscale h)
  · exact no_cp_minor (m:=6) ha.turn (by omega) (unscale h)
  · exact no_cp_minor (m:=6) ha.turn.turn (by omega) (unscale h)
  · exact no_error_minor (m:=6) (by decide) hd hδ hC hc ha hf hvol (unscale h)
  · exact no_error_minor (m:=6) (by decide) hd hδ hC hc ha.turn hf.turn hvol (unscale h)
  · exact no_error_minor (m:=6) (by decide) hd hδ hC hc ha.turn.turn hf.turn.turn hvol (unscale h)

end TongWorld.ArithmeticCuts.TriCut
