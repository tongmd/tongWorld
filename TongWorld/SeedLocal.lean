import TongWorld.SeedPerturb
import TongWorld.SeedCover
import TongWorld.DerivativeCover

/-! # Three local constructions for prescribed divisibility -/

namespace TongWorld.ArithmeticCuts
open Polynomial
variable {n m p a b L R : ℕ} [NeZero n]

/-- A monic polynomial can be lifted to the integers without changing its degree. -/
private theorem seed_lift (P : (ZMod m)[X]) (hP : P.Monic) :
    ∃ F : ℤ[X], F.map (Int.castRingHom (ZMod m)) = P ∧ F.natDegree = P.natDegree ∧ F.Monic :=
  lifts_and_natDegree_eq_and_monic
    ((mem_lifts P).mpr (Polynomial.map_surjective (Int.castRingHom (ZMod m))
      ZMod.intCast_surjective P)) hP

/-- The separable case permits a unit seed. -/
theorem seed_unramified (hm : 2 ≤ m) (hc : Nat.Coprime n m)
    (hw : WindowCover n m L R) : SeedCover n m L R 1 := by
  obtain ⟨A,B,W,hA,dA,hB,dB,h₁,h₂⟩ := split_cover_free (NeZero.pos _) hm hc hw
  obtain ⟨F,hF,dF,hf⟩ := seed_lift A hA
  obtain ⟨G,hG,dG,hg⟩ := seed_lift B hB
  refine ⟨F,G,hf,dF.trans dA,hg,dG.trans dB,fun P Q hp hP hQ => residue_start hp W ?_ ?_⟩
  · rwa [hP,hF]
  · rwa [hQ,hG]

/-- Every cover over the field permits a seed containing just one
copy of the characteristic. -/
theorem seed_field (hp : p.Prime) (hw : WindowCover n p L R) :
    SeedCover n p L R p := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,Q,hp',dp,hq,dq,h⟩ := hw
  obtain ⟨A,B,U,V,ha,hb,ea,eb,he⟩ := seed_perturb hp P Q hp' hq
  exact seed_bezout A B U V ha (by rw [← ha.natDegree_map (Int.castRingHom (ZMod p)),ea,dp])
    hb (by rw [← hb.natDegree_map (Int.castRingHom (ZMod p)),eb,dq])
    (by rwa [Polynomial.map_mul,ea,eb]) he

/-- At an exact factorization the period derivative gives a seed at
the valuation of n if that valuation is below the modulus precision. -/
theorem seed_derivative (hp : p.Prime) (hab : a < b)
    (hn : ∃ u, n=p^a*u ∧ Nat.Coprime u p)
    (hl : L+R=n) (hw : WindowCover n (p^b) L R) : SeedCover n (p^b) L R (p^a) := by
  have hm : 2 ≤ p^b := Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨A,B,hA,dA,hB,dB,h⟩ := window_cover_eq hm (NeZero.pos _) hl hw
  obtain ⟨F,hF,dF,hf⟩ := seed_lift A hA
  obtain ⟨G,hG,dG,hg⟩ := seed_lift B hB
  have he : (F*G).map (Int.castRingHom (ZMod (p^b))) = X^n-1 := by
    rw [Polynomial.map_mul,hF,hG,h]
  obtain ⟨U,V,hUV⟩ := derivative_cover hp hab hn F G he
  exact seed_bezout F G U V hf (dF.trans dA) hg (dG.trans dB) he.symm.dvd hUV

end TongWorld.ArithmeticCuts
