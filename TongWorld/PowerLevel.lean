import TongWorld.PowerNecessary
import TongWorld.PowerExact
import TongWorld.PowerTransfer
import TongWorld.PowerJoin
import TongWorld.WindowAll

/-! # Exact cyclic cover and growth laws for prime power periods -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {p a b n L R u : ℕ}

/-- A multiple of the period polynomial gives no advantage over padding
a factorization, even at repeated roots and with slack in both degrees. -/
theorem ram_cover_iff (hp : p.Prime) (hb : 0 < b) :
    WindowCover (p^a) (p^b) L R ↔ p^a ≤ L + ramCap p a b R := by
  have hm : 2 ≤ p^b := Nat.one_lt_pow hb.ne' hp.one_lt
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    obtain ⟨A,B,G,hA,dA,hB,dB,he⟩ := power_cover_int hm h
    rw [Nat.cast_pow] at he
    exact ram_necessary hp hb A B G (hA.map _).ne_zero (hB.map _).ne_zero dA.le dB.le he
  · intro h
    obtain ⟨A,B,hA,dA,hB,dB,he⟩ := ram_exact (a := a) (R := R) hp hb
    apply power_cover_of_int hm A B hA (by omega) hB
      (dB.le.trans (ramCap_le hp).1)
    rwa [Nat.cast_pow]

/-- Exactly the fixed points of the degree algorithm occur in factorizations. -/
theorem ram_factor_iff (hp : p.Prime) (hb : 0 < b) :
    (∃ P Q : Polynomial (ZMod (p^b)), P.Monic ∧ P.natDegree = p^a-R ∧
      Q.Monic ∧ Q.natDegree = R ∧ P*Q = X^(p^a) - 1) ↔ ramCap p a b R = R := by
  have h := ramCap_le (a := a) (b := b) (R := R) hp
  have hm : 2 ≤ p^b := Nat.one_lt_pow hb.ne' hp.one_lt
  letI : Fact (1 < p^b) := ⟨hm⟩
  constructor
  · rintro ⟨P,Q,hP,dP,hQ,dQ,he⟩
    have hd := congrArg natDegree he
    rw [hP.natDegree_mul hQ,dP,dQ] at hd
    have deg : (X^(p^a) - 1 : Polynomial (ZMod (p^b))).natDegree = p^a := by
      simpa using (natDegree_X_pow_sub_C (r := (1 : ZMod (p^b))) (n := p^a))
    rw [deg] at hd
    have ht := (ram_cover_iff (a:=a) (L:=p^a-R) (R:=R) hp hb).mp
      ⟨P,Q,hP,dP,hQ,dQ,he.symm.dvd⟩
    omega
  · intro he
    exact window_cover_eq hm (pow_pos hp.pos _) (by omega)
      ((ram_cover_iff hp hb).mpr (by omega))

/-- A closed recursion on the exponents replaces the modular polynomial search. -/
theorem ram_level (hp : p.Prime) (hn : n = p^a) (hb : 0 < b) (hr : 0 < R) (hR : R < n) :
    cycleLevel n (p^b) R = max R (n - ramCap p a b R) := by
  subst n
  have hm : 2 ≤ p^b := Nat.one_lt_pow hb.ne' hp.one_lt
  have eq (K : ℕ) : cycleLevel (p^a) (p^b) R ≤ K ↔ R ≤ K ∧ p^a ≤ K + ramCap p a b R := by
    rw [cycle_level_iff hm hr hR,ram_cover_iff hp hb]
  exact Nat.le_antisymm ((eq _).mpr (by omega)) (by
    have := (eq _).mp le_rfl
    omega)

theorem ram_growth [NeZero n] (hp : p.Prime) (hn : n = p^a) (hb : 0 < b)
    (hr : 0 < R) (hR : R < n) :
    CycleGrowth n (p^b) R (max R (n - ramCap p a b R)) R := by
  rw [← ram_level hp hn hb hr hR]
  exact cycle_rank_growth (Nat.one_lt_pow hb.ne' hp.one_lt) hr hR

/-- At the other primes only the factor degrees over the residue fields matter. -/
theorem ram_join (hp : p.Prime) (hn : n = p^a) (hb : 0 < b) (hu : 0 < u)
    (hc : Nat.Coprime p u) (hr : 0 < R) (hR : R < n) :
    cycleLevel n (p^b*u) R = max (n - ramCap p a b R) (windowLevel n u R) := by
  have eq (K : ℕ) : cycleLevel n (p^b*u) R ≤ K ↔
      max (n - ramCap p a b R) (windowLevel n u R) ≤ K := by
    rw [cycle_level_power_join hp hn hb hu hc hr hR,ram_level hp hn hb hr hR,
      ← window_level_le_iff hr hR]
    have := (window_test (m:=u) hr hR).1
    omega
  exact Nat.le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

end TongWorld.ArithmeticCuts
