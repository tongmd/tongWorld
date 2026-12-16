import TongWorld.PolyVolume
import TongWorld.TriThreshold

/-! # Denominator bounds from polynomial three-slice tests -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {n p d R t L : ℕ}

/-- A minor of size 2(t+1) on the numerator or size 2L on the error
in any cyclic ordering suffices. The two sizes can differ. -/
theorem poly_threshold [Fact p.Prime] {δ C : ℝ} {A H F : Table n ℤ}
    (hn : 0 < n) (hL : 0 < L) (hR : R ≤ t)
    (detect : ∀ {U V : Table n (ZMod p)}, Splits U V →
      (flat U).rank ≤ t → (flat V).rank ≤ L-1 →
      (flat (turn U)).rank ≤ t → (flat (turn V)).rank ≤ L-1 →
      (flat (turn (turn U))).rank ≤ t → (flat (turn (turn V))).rank ≤ L-1 →
      (PolyDetected (t+1) U ∨ PolyDetected (t+1) (turn U) ∨ PolyDetected (t+1) (turn (turn U))) ∨
      (PolyDetected L V ∨ PolyDetected L (turn V) ∨ PolyDetected L (turn (turn V))))
    (hd : 0 < d) (hu : ¬ p ∣ d) (hδ : 0 ≤ δ) (hC : 1 ≤ C) (hc : PolyBound n p L C)
    (ha : CP R A) (hf : Grid d δ A H F)
    (ht : ∀ i j k, H i j k ≡ topSum (n-1) i j k [ZMOD (p:ℤ)]) :
    1 ≤ (d:ℝ)^R * (((2*L:ℕ):ℝ)*(C*δ))^L := by
  by_contra! hvol
  have hflat : (d:ℝ)^R * ((L:ℝ)*δ)^L < 1 := by
    have hle : (L:ℝ)*δ ≤ ((2*L:ℕ):ℝ)*(C*δ) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hδ
      exact le_trans (by exact_mod_cast (show L ≤ 2*L by omega)) (le_mul_of_one_le_right
        (Nat.cast_nonneg (2*L)) hC)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) hle _) (by positivity)) hvol
  obtain ⟨ha₁,hf₁⟩ := flat_grid (p:=p) (m:=L) hL hd hδ ha hf hflat
  obtain ⟨ha₂,hf₂⟩ := flat_grid (p:=p) (m:=L) hL hd hδ ha.turn hf.turn hflat
  obtain ⟨ha₃,hf₃⟩ := flat_grid (p:=p) (m:=L) hL hd hδ ha.turn.turn hf.turn.turn hflat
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
  rcases detect hs
    ((koszul_scale u _).trans (ha₁.trans hR)) ((koszul_scale u _).trans (Nat.le_sub_one_of_lt hf₁))
    ((koszul_scale u _).trans (ha₂.trans hR)) ((koszul_scale u _).trans (Nat.le_sub_one_of_lt hf₂))
    ((koszul_scale u _).trans (ha₃.trans hR)) ((koszul_scale u _).trans (Nat.le_sub_one_of_lt hf₃))
      with (h|h|h)|(h|h|h)
  · exact no_cp_poly (m:=t+1) ha (by omega) (PolyDetected.unscale h)
  · exact no_cp_poly (m:=t+1) ha.turn (by omega) (PolyDetected.unscale h)
  · exact no_cp_poly (m:=t+1) ha.turn.turn (by omega) (PolyDetected.unscale h)
  · exact no_error_poly (m:=L) hL hd hδ hC hc ha hf hvol (PolyDetected.unscale h)
  · exact no_error_poly (m:=L) hL hd hδ hC hc ha.turn hf.turn hvol (PolyDetected.unscale h)
  · exact no_error_poly (m:=L) hL hd hδ hC hc ha.turn.turn hf.turn.turn hvol (PolyDetected.unscale h)

/-- Polynomial contractions may be chosen separately for each split. -/
theorem poly_lower [NeZero n] [Fact p.Prime] {e : ℕ}
    (hn : n=p^e) (hL : 0 < L) (hR : R ≤ t)
    (detect : ∀ {U V : Table n (ZMod p)}, Splits U V →
      (flat U).rank ≤ t → (flat V).rank ≤ L-1 →
      (flat (turn U)).rank ≤ t → (flat (turn V)).rank ≤ L-1 →
      (flat (turn (turn U))).rank ≤ t → (flat (turn (turn V))).rank ≤ L-1 →
      (PolyDetected (t+1) U ∨ PolyDetected (t+1) (turn U) ∨ PolyDetected (t+1) (turn (turn U))) ∨
      (PolyDetected L V ∨ PolyDetected L (turn V) ∨ PolyDetected L (turn (turn V))))
    : ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^L := by
  obtain ⟨C,hC,hc⟩ := poly_bound n p L
  apply koszul_transfer (K:=((2*L:ℕ):ℝ)*C) Fact.out hn (by positivity)
  intro d δ hd hu hδ A H F a b w ha hf he ht
  rw [mul_assoc]
  exact poly_threshold (A:=A) (H:=H) (F:=F) (NeZero.pos n) hL hR detect
    hd hu hδ.le hC hc ⟨a,b,w,ha⟩ ⟨hf,he⟩ ht

end TongWorld.ArithmeticCuts.TriCut
