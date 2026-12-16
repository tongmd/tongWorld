import TongWorld.MixedVolume
import TongWorld.TriThreshold

/-! # Denominator bounds from ordinary and mixed three-slice tests -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {n p d R t L : ℕ}

private def CombinedBound (n p L : ℕ) [Fact p.Prime] (C : ℝ) : Prop :=
  ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ C₁ ≤ C ∧ C₂ ≤ C ∧
    PolyBound n p L C₁ ∧ Uniform n p C₂

private theorem combined_bound (n p L : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 1 ≤ C ∧ CombinedBound n p L C := by
  obtain ⟨C₁,h₁,hp⟩ := poly_bound n p L
  obtain ⟨C₂,h₂,hu⟩ := uniform_bound n p
  exact ⟨max C₁ C₂,h₁.trans (le_max_left _ _),C₁,C₂,h₁,h₂,le_max_left _ _,le_max_right _ _,hp,hu⟩

section
variable [Fact p.Prime] {A H F : Table n ℤ} {δ C : ℝ} {m : ℕ}

private theorem no_cp_either (ha : CP R A) (hm : R < m) :
    ¬ EitherDetected m (reduce p A) := by
  rintro (h|h)
  · exact no_cp_poly ha hm h
  · exact no_cp_mixed ha hm h

private theorem no_error_either (hm : 0 < m) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hc : CombinedBound n p m C) (ha : CP R A) (hf : Grid d δ A H F)
    (hlt : (d:ℝ)^R * (((2*m:ℕ):ℝ)*(C*δ))^m < 1) : ¬ EitherDetected m (reduce p F) := by
  obtain ⟨C₁,C₂,h₁,h₂,hl,hr,hp,hu⟩ := hc
  have aux (x : ℝ) (hx : 1 ≤ x) (hl : x ≤ C) :
      (d:ℝ)^R * (((2*m:ℕ):ℝ)*(x*δ))^m < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hδ) (by positivity)) _) (by positivity)) hlt
  rintro (h|h)
  · exact no_error_poly hm hd hδ h₁ hp ha hf (aux _ h₁ hl) h
  · exact no_error_mixed hm hd hδ h₂ hu ha hf (aux _ h₂ hr) h

end

/-- A minor of size 2(t+1) on the numerator or size 2L on the error
in any cyclic ordering suffices. The two sizes can differ. -/
private theorem mixed_threshold [Fact p.Prime] {δ C : ℝ} {A H F : Table n ℤ}
    (hn : 0 < n) (hL : 0 < L) (hR : R ≤ t)
    (detect : ∀ {U V : Table n (ZMod p)}, Splits U V →
      (flat U).rank ≤ t → (flat V).rank ≤ L-1 →
      (flat (turn U)).rank ≤ t → (flat (turn V)).rank ≤ L-1 →
      (flat (turn (turn U))).rank ≤ t → (flat (turn (turn V))).rank ≤ L-1 →
      (EitherDetected (t+1) U ∨ EitherDetected (t+1) (turn U) ∨ EitherDetected (t+1) (turn (turn U))) ∨
      (EitherDetected L V ∨ EitherDetected L (turn V) ∨ EitherDetected L (turn (turn V))))
    (hd : 0 < d) (hu : ¬ p ∣ d) (hδ : 0 ≤ δ) (hC : 1 ≤ C) (hc : CombinedBound n p L C)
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
  · exact no_cp_either (m:=t+1) ha (by omega) (EitherDetected.unscale h)
  · exact no_cp_either (m:=t+1) ha.turn (by omega) (EitherDetected.unscale h)
  · exact no_cp_either (m:=t+1) ha.turn.turn (by omega) (EitherDetected.unscale h)
  · exact no_error_either (m:=L) hL hd hδ hc ha hf hvol (EitherDetected.unscale h)
  · exact no_error_either (m:=L) hL hd hδ hc ha.turn hf.turn hvol (EitherDetected.unscale h)
  · exact no_error_either (m:=L) hL hd hδ hc ha.turn.turn hf.turn.turn hvol (EitherDetected.unscale h)

/-- Each split may use either test and either summand in any cyclic order. -/
theorem mixed_lower [NeZero n] [Fact p.Prime] {e : ℕ}
    (hn : n=p^e) (hL : 0 < L) (hR : R ≤ t)
    (detect : ∀ {U V : Table n (ZMod p)}, Splits U V →
      (flat U).rank ≤ t → (flat V).rank ≤ L-1 →
      (flat (turn U)).rank ≤ t → (flat (turn V)).rank ≤ L-1 →
      (flat (turn (turn U))).rank ≤ t → (flat (turn (turn V))).rank ≤ L-1 →
      (EitherDetected (t+1) U ∨ EitherDetected (t+1) (turn U) ∨ EitherDetected (t+1) (turn (turn U))) ∨
      (EitherDetected L V ∨ EitherDetected L (turn V) ∨ EitherDetected L (turn (turn V))))
    : ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^L := by
  obtain ⟨C,hC,hc⟩ := combined_bound n p L
  apply koszul_transfer (K:=((2*L:ℕ):ℝ)*C) Fact.out hn (by positivity)
  intro d δ hd hu hδ A H F a b w ha hf he ht
  rw [mul_assoc]
  exact mixed_threshold (A:=A) (H:=H) (F:=F) (NeZero.pos n) hL hR detect
    hd hu hδ.le hC hc ⟨a,b,w,ha⟩ ⟨hf,he⟩ ht

end TongWorld.ArithmeticCuts.TriCut
