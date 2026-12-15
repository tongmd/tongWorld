import TongWorld.WindowUpper
import TongWorld.ResidueCover

/-! # Local prescriptions for the two recurrences -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {n m u v D L R d : ℕ}

theorem window_cover_reduce (hu : 2 ≤ u) (hd : u ∣ m) (h : WindowCover n m L R) :
    WindowCover n u L R := by
  letI : Fact (1 < u) := ⟨hu⟩
  let f := ZMod.castHom hd (ZMod u)
  obtain ⟨P,Q,hP,hL,hQ,hR,hPQ⟩ := h
  exact ⟨_,_,hP.map f,(hP.natDegree_map f).trans hL,hQ.map f,
    (hQ.natDegree_map f).trans hR,by simpa using Polynomial.map_dvd f hPQ⟩

private theorem residue_single (P : (ZMod u)[X]) (hP : P.Monic) (hD : P.natDegree = D) :
    ∃ F : ℤ[X], F.Monic ∧ F.natDegree = D ∧ F.map (Int.castRingHom (ZMod u)) = P := by
  let f := Int.castRingHom (ZMod u)
  have h : P ∈ lifts f :=
    (mem_lifts P).mpr (Polynomial.map_surjective f ZMod.intCast_surjective P)
  obtain ⟨F,hF,hD',hF'⟩ := lifts_and_natDegree_eq_and_monic h hP
  exact ⟨F,hF',hD'.trans hD,hF⟩

/-- Empty sets of primes correspond to modulus one. The leading
coefficient is imposed only at the nontrivial components. -/
private theorem residue_monic (hu : 0 < u) (hv : 0 < v) (hc : Nat.Coprime u v)
    (P : (ZMod u)[X]) (Q : (ZMod v)[X])
    (hp : 1 < u → P.Monic ∧ P.natDegree = D)
    (hq : 1 < v → Q.Monic ∧ Q.natDegree = D) :
    ∃ F : ℤ[X], F.Monic ∧ F.natDegree = D ∧ F.map (Int.castRingHom (ZMod u)) = P ∧
      F.map (Int.castRingHom (ZMod v)) = Q := by
  rcases (show 1 ≤ u from hu).eq_or_lt with hu|hu
  · subst u
    rcases (show 1 ≤ v from hv).eq_or_lt with hv|hv
    · subst v
      exact ⟨X^D,monic_X_pow D,natDegree_X_pow _,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    obtain ⟨F,hF,hD,hG⟩ := residue_single Q (hq hv).1 (hq hv).2
    exact ⟨F,hF,hD,Subsingleton.elim _ _,hG⟩
  rcases (show 1 ≤ v from hv).eq_or_lt with hv|hv
  · subst v
    obtain ⟨F,hF,hD,hG⟩ := residue_single P (hp hu).1 (hp hu).2
    exact ⟨F,hF,hD,hG,Subsingleton.elim _ _⟩
  letI : Fact (1 < u) := ⟨hu⟩
  exact window_monic_crt hc P Q (hp hu).1 (hp hu).2 (hq hv).1 (hq hv).2

/-- Select two integral monic polynomials. At one component we
prescribe a splitting of d. At the other, a cover suffices. -/
theorem residue_match {g h : ℕ} (hu : 0 < g*d) (hv : 0 < h) (hc : Nat.Coprime (g*d) h)
    (hs : 1 < g*d → SplitCover n g L R d) (hw : 1 < h → WindowCover n h L R) :
    ∃ (P Q : ℤ[X]) (W : (ZMod (g*d))[X]), P.Monic ∧ P.natDegree = L ∧
      Q.Monic ∧ Q.natDegree = R ∧
      X^n-1 ∣ P.map (Int.castRingHom (ZMod (g*d)))*W ∧
      X^n-1 ∣ Q.map (Int.castRingHom (ZMod (g*d)))*(C (d:ZMod (g*d))-W) ∧
      X^n-1 ∣ (P*Q).map (Int.castRingHom (ZMod h)) := by
  have ha : ∃ P Q W : (ZMod (g*d))[X],
      (1 < g*d → P.Monic ∧ P.natDegree = L) ∧
      (1 < g*d → Q.Monic ∧ Q.natDegree = R) ∧
      X^n-1 ∣ P*W ∧ X^n-1 ∣ Q*(C (d:ZMod (g*d))-W) := by
    by_cases ht : 1 < g*d
    · obtain ⟨P,Q,W,hP,hL,hQ,hR,h⟩ := hs ht
      exact ⟨P,Q,W,fun _ => ⟨hP,hL⟩,fun _ => ⟨hQ,hR⟩,h⟩
    exact ⟨0,0,0,fun h => (ht h).elim,fun h => (ht h).elim,by simp⟩
  have hb : ∃ P Q : (ZMod h)[X], (1 < h → P.Monic ∧ P.natDegree = L) ∧
      (1 < h → Q.Monic ∧ Q.natDegree = R) ∧ X^n-1 ∣ P*Q := by
    by_cases ht : 1 < h
    · obtain ⟨P,Q,hP,hL,hQ,hR,hh⟩ := hw ht
      exact ⟨P,Q,fun _ => ⟨hP,hL⟩,fun _ => ⟨hQ,hR⟩,hh⟩
    exact ⟨0,0,fun h => (ht h).elim,fun h => (ht h).elim,by simp⟩
  obtain ⟨P,Q,W,hP,hQ,h₁,h₂⟩ := ha
  obtain ⟨A,B,hA,hB,h₃⟩ := hb
  obtain ⟨F,hF,hL,hFP,hFA⟩ := residue_monic hu hv hc P A hP hA
  obtain ⟨G,hG,hR,hGQ,hGB⟩ := residue_monic hu hv hc Q B hQ hB
  refine ⟨F,G,W,hF,hL,hG,hR,?_,?_,?_⟩
  · rwa [hFP]
  · rwa [hGQ]
  · rwa [Polynomial.map_mul,hFA,hGB]

end TongWorld.ArithmeticCuts
