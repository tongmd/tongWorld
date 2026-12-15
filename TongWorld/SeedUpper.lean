import TongWorld.ResidueBezout
import TongWorld.ResidueMatch
import TongWorld.SeedCover

/-! # Combining local seeds with an unrestricted cover -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- A local seed on g and a cover on h suffice. The denominators have
exactly the prescribed gcd with M, even if the auxiliary Bézout
identity introduces factors supported on M. -/
theorem seed_upper {n g h d L R M : ℕ} [NeZero n]
    (hm : 2 ≤ g*h) (hr : 0 < R) (hR : R ≤ L) (hM : 0 < M) (hd : 0 < d)
    (hc : Nat.Coprime (g*d) h) (hhM : Nat.Coprime h M)
    (hs : SeedCover n g L R d) (hw : 1 < h → WindowCover n h L R) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ D : ℕ, D ≤ C*t^L ∧ MultiFeasible (fun i j : ZMod n => i+j) (g*h) R D (B/(t:ℝ)^R) ∧
        Nat.gcd D M = Nat.gcd d M := by
  have hm' : 0 < g*h := by omega
  have hg := Nat.pos_of_mul_pos_right hm'
  have hh := Nat.pos_of_mul_pos_left hm'
  obtain ⟨A,B,hA,dA,hB,dB,hs⟩ := hs
  let f₀ := Int.castRingHom (ZMod (g*d))
  have hx : ∃ F G : (ZMod h)[X], (1 < h → F.Monic ∧ F.natDegree = L) ∧
      (1 < h → G.Monic ∧ G.natDegree = R) ∧ X^n-1 ∣ F*G := by
    by_cases h' : 1 < h
    · obtain ⟨F,G,hF,dF,hG,dG,h⟩ := hw h'
      exact ⟨F,G,fun _ => ⟨hF,dF⟩,fun _ => ⟨hG,dG⟩,h⟩
    exact ⟨0,0,fun hh => (h' hh).elim,fun hh => (h' hh).elim,by simp⟩
  obtain ⟨F,G,hF,hG,hFG⟩ := hx
  have lift (A : ℤ[X]) {k : ℕ} (ha : A.Monic) (da : A.natDegree=k) (hh : 1 < g*d) :
      (A.map f₀).Monic ∧ (A.map f₀).natDegree=k := by
    letI : Fact (1 < g*d) := ⟨hh⟩
    exact ⟨ha.map f₀,(ha.natDegree_map f₀).trans da⟩
  obtain ⟨P₀,hP₀,dP₀,h₁,eP⟩ := residue_monic (Nat.mul_pos hg hd) hh hc _ _ (lift A hA dA) hF
  obtain ⟨Q₀,hQ₀,dQ₀,h₂,eQ⟩ := residue_monic (Nat.mul_pos hg hd) hh hc _ _ (lift B hB dB) hG
  have h₃ : X^n-1 ∣ (P₀*Q₀).map (Int.castRingHom (ZMod h)) := by
    rwa [Polynomial.map_mul,eP,eQ]
  let K := g*h*(d*M)
  have hK : 2 ≤ K := hm.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hd hM))
  letI : Fact (1 < K) := ⟨hK⟩
  let f := Int.castRingHom (ZMod K)
  obtain ⟨q,P,Q,x,hq,hKq,hP,dP,hi,hQ,dQ,hPP,hQQ,hx,hxP,hxQ,hx'⟩ :=
    window_lift hK (hr.trans_le hR) _ _ (hP₀.map f) ((hP₀.natDegree_map f).trans dP₀)
      (hQ₀.map f) ((hQ₀.natDegree_map f).trans dQ₀)
  letI : Fact q.Prime := ⟨hq⟩
  have hgK : g*d ∣ K := mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hhK : h ∣ K := (dvd_mul_left h g).trans (dvd_mul_right _ _)
  rw [← window_restrict hgK hPP] at h₁
  rw [← window_restrict hgK hQQ] at h₂
  rw [Polynomial.map_mul,← window_restrict hhK hPP,← window_restrict hhK hQQ,
    ← Polynomial.map_mul] at h₃
  obtain ⟨z₁,hz₁,he₁⟩ := hs P Q hP h₁ h₂
  obtain ⟨b,U,V,hb,hbq,hUV⟩ := window_bezout P Q x hP dP hQ dQ hxP hxQ hx'
  obtain ⟨z₀,hz₀,he₀⟩ := window_start P Q U V hP h₃ hUV
  obtain ⟨a,c,rfl,ha,haM,hca,haq⟩ := residue_separate hb hh
    (Nat.mul_pos (Nat.mul_pos hg hd) hM) (Nat.coprime_mul_iff_right.mpr ⟨hc.symm,hhM⟩) hbq
  obtain ⟨hag,haM⟩ := Nat.coprime_mul_iff_right.mp haM
  obtain ⟨z,hz,he⟩ := residue_combine (Nat.coprime_mul_iff_right.mpr ⟨hc,hag.symm⟩)
    hca hz₀ hz₁ he₀ he₁
  obtain ⟨hmq,hdMq⟩ := Nat.coprime_mul_iff_left.mp hKq
  obtain ⟨hdq,hMq⟩ := Nat.coprime_mul_iff_left.mp hdMq
  have h := window_seed_upper hm hr hR (Nat.mul_pos hd ha) hq hmq
    (Nat.coprime_mul_iff_left.mpr ⟨hdq,haq⟩) hMq.symm P Q x hP dP hi hQ dQ hx hxP z hz he
  rwa [haM.gcd_mul_right_cancel d] at h

end TongWorld.ArithmeticCuts
