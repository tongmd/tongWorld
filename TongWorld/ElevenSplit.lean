import TongWorld.WindowPairs
import TongWorld.ElevenGauss
import TongWorld.WindowGlue

/-! # A sextic and a quintic at order eleven -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- Every return before step ten modulo eleven occurs at step two
or step five. The nontrivial fifth roots give the Gauss case. -/
private theorem eleven_returns (p j : ℕ) (hj : 0 < j) (hj' : j ≤ 9)
    (h : p^j ≡ 1 [MOD 11]) :
    p^2 ≡ 1 [MOD 11] ∨ (p^5 ≡ 1 [MOD 11] ∧
      (p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 9)) := by
  have ht : ∀ a : Fin 11, ∀ k : Fin 10, 0 < k.val →
      a.val^k.val % 11 = 1 → a.val^2 % 11 = 1 ∨ (a.val^5 % 11 = 1 ∧
        (a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 9)) := by decide
  change p^j % 11 = 1 at h
  change p^2 % 11 = 1 ∨ (p^5 % 11 = 1 ∧ _)
  rw [Nat.pow_mod] at h
  rw [Nat.pow_mod p 2, Nat.pow_mod p 5]
  exact ht ⟨p % 11,Nat.mod_lt _ (by decide)⟩ ⟨j,by omega⟩ hj h

/-- There is no further change of the obstruction through rank nine. -/
theorem eleven_large_obstruction {m R : ℕ} (h5 : 5 ≤ R) (hR : R ≤ 9) :
    primeObstruction 11 m R ↔ primeObstruction 11 m 5 := by
  constructor
  · rintro (h | ⟨p,hp,hd,hne,h⟩)
    · exact .inl h
    exact .inr ⟨p,hp,hd,hne,fun j hj hj' => h j hj (hj'.trans h5)⟩
  · rintro (h | ⟨p,hp,hd,hne,h⟩)
    · exact .inl h
    refine .inr ⟨p,hp,hd,hne,fun j hj hj' hr => ?_⟩
    rcases eleven_returns p j hj (hj'.trans hR) hr with h2 | ⟨h5',_⟩
    · exact h 2 (by decide) (by decide) h2
    · exact h 5 (by decide) le_rfl h5'

/-- Outside the rank-five obstruction, factor the period into a
sextic and a quintic, allowing mixtures of the two local splitting types. -/
theorem eleven_split {m : ℕ} (hm : 2 ≤ m) (hs : ¬primeObstruction 11 m 5) :
    ∃ P Q : Polynomial (ZMod m), P.Monic ∧ P.natDegree = 6 ∧ Q.Monic ∧
      Q.natDegree = 5 ∧ P*Q = X^11 - 1 := by
  refine window_cover_eq hm (by decide : 0 < 11) (by decide : 6+5 = 11) (window_glue hm ?_)
  intro p k hp hk hpm
  have hpk : 2 ≤ p^k := one_lt_pow₀ hp.one_lt hk.ne'
  by_cases hg : p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 9
  · obtain ⟨P,Q,hP,dP,hQ,dQ,h⟩ := eleven_gauss hp hk hg
    exact window_pad hpk P Q hP dP.le hQ dQ.le h
  have hsplit : OddSplit 5 (p^k) := by
    apply odd_factors (r := 5) (by decide) hpk (fun hd => hs (.inl (hd.trans hpm)))
    intro q hq hd hne
    have he : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
    subst q
    by_contra hn
    refine hs (.inr ⟨p,hp,hd.trans hpm,hne,fun j hj hj' hh => ?_⟩)
    exact (eleven_returns p j hj (by omega) hh).elim hn (fun h => hg h.2)
  obtain ⟨P,Q,hP,dP,hQ,dQ,h⟩ := window_pairs hpk hsplit (by decide : 5 ≤ 2*5+1)
  exact window_pad hpk P Q hP dP.le hQ dQ.le h

end TongWorld.ArithmeticCuts
