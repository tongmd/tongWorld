import TongWorld.TriGrid
import TongWorld.KoszulLower

/-! # Converting field minor tests into denominator bounds -/

namespace TongWorld.ArithmeticCuts.TriCut

variable {n p d R t L : ℕ}

private theorem unscale {K : Type*} [Field K] {T : Table n K} {u : K}
    (h : Detected L (u • T)) : Detected L T := by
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

/-- A minor of size 2(t+1) on the numerator or size 2L on the error
in any cyclic ordering suffices. The two sizes can differ. -/
theorem tri_threshold [Fact p.Prime] {δ C : ℝ} {A H F : Table n ℤ}
    (hn : 0 < n) (hL : 0 < L) (hR : R ≤ t)
    (detect : ∀ {U V : Table n (ZMod p)}, Splits U V →
      (flat U).rank ≤ t → (flat V).rank ≤ L-1 →
      (flat (turn U)).rank ≤ t → (flat (turn V)).rank ≤ L-1 →
      (flat (turn (turn U))).rank ≤ t → (flat (turn (turn V))).rank ≤ L-1 →
      (Detected (t+1) U ∨ Detected (t+1) (turn U) ∨ Detected (t+1) (turn (turn U))) ∨
      (Detected L V ∨ Detected L (turn V) ∨ Detected L (turn (turn V))))
    (hd : 0 < d) (hu : ¬ p ∣ d) (hδ : 0 ≤ δ) (hC : 1 ≤ C) (hc : Uniform n p C)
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
  · exact no_cp_minor (m:=t+1) ha (by omega) (unscale h)
  · exact no_cp_minor (m:=t+1) ha.turn (by omega) (unscale h)
  · exact no_cp_minor (m:=t+1) ha.turn.turn (by omega) (unscale h)
  · exact no_error_minor (m:=L) hL hd hδ hC hc ha hf hvol (unscale h)
  · exact no_error_minor (m:=L) hL hd hδ hC hc ha.turn hf.turn hvol (unscale h)
  · exact no_error_minor (m:=L) hL hd hδ hC hc ha.turn.turn hf.turn.turn hvol (unscale h)

/-- A field test for forcing the full exponent. The three numerator
ranks are bounded by R and the three error ranks are strictly below n. -/
def FullTest (n R : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ {U V : Table n K}, Splits U V →
    (flat U).rank ≤ R → (flat V).rank < n →
    (flat (turn U)).rank ≤ R → (flat (turn V)).rank < n →
    (flat (turn (turn U))).rank ≤ R → (flat (turn (turn V))).rank < n →
    Detected n V ∨ Detected n (turn V) ∨ Detected n (turn (turn V))

theorem tri_full_lower [NeZero n] [Fact p.Prime] (hn : n=p^t)
    (detect : FullTest n R (ZMod p)) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^n := by
  obtain ⟨C,hC,hc⟩ := uniform_bound n p
  have hn' := NeZero.pos n
  apply koszul_transfer (K:=((2*n:ℕ):ℝ)*C) Fact.out hn (by positivity)
  intro d δ hd hu hδ A H F a b c ha hf he ht
  rw [mul_assoc]
  refine tri_threshold (A:=A) (H:=H) (F:=F) hn' hn' (le_refl R) ?_
    hd hu hδ.le hC hc ⟨a,b,c,ha⟩ ⟨hf,he⟩ ht
  intro U V hs ha₁ hb₁ ha₂ hb₂ ha₃ hb₃
  exact .inr (detect hs ha₁ (by omega) ha₂ (by omega) ha₃ (by omega))

end TongWorld.ArithmeticCuts.TriCut
