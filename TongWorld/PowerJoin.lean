import TongWorld.ResidueMatch
import TongWorld.WindowSearch
import TongWorld.WindowReturns
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Combining cyclic cover degrees across coprime moduli -/

namespace TongWorld.ArithmeticCuts

variable {n m u R L p a b : ℕ}

/-- A fixed pair of degrees works modulo a coprime product precisely
when it works modulo both components. -/
theorem window_cover_coprime (hm : 2 ≤ m) (hu : 2 ≤ u) (hc : Nat.Coprime m u) :
    WindowCover n (m*u) L R ↔ WindowCover n m L R ∧ WindowCover n u L R := by
  refine ⟨fun h => ⟨window_cover_reduce hm (dvd_mul_right _ _) h,
    window_cover_reduce hu (dvd_mul_left _ _) h⟩,?_⟩
  rintro ⟨h₁,h₂⟩
  refine window_glue (hm.trans (Nat.le_mul_of_pos_right m (by omega : 0 < u))) ?_
  intro q k hq hk hd
  have ht : IsPrimePow (q^k) := (isPrimePow_nat_iff _).mpr ⟨q,k,hq,hk,rfl⟩
  rcases (hc.isPrimePow_dvd_mul ht).mp hd with h|h
  · exact window_cover_reduce ht.one_lt h h₁
  · exact window_cover_reduce ht.one_lt h h₂

/-- Both local covers can be padded to the larger minimum degree. -/
theorem cycle_level_coprime (hm : 2 ≤ m) (hu : 2 ≤ u) (hc : Nat.Coprime m u)
    (hr : 0 < R) (hR : R < n) :
    cycleLevel n (m*u) R = max (cycleLevel n m R) (cycleLevel n u R) := by
  have hm' := hm.trans (Nat.le_mul_of_pos_right m (by omega : 0 < u))
  have eq (L : ℕ) : cycleLevel n (m*u) R ≤ L ↔
      max (cycleLevel n m R) (cycleLevel n u R) ≤ L := by
    rw [max_le_iff,cycle_level_iff hm' hr hR,cycle_level_iff hm hr hR,
      cycle_level_iff hu hr hR,window_cover_coprime hm hu hc]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

/-- The exact factor degrees at the primes of u are monotone in L. -/
theorem window_level_le_iff (hr : 0 < R) (hR : R < n) :
    windowLevel n u R ≤ L ↔ WindowTest n u R L := by
  refine ⟨fun h => ?_,window_least⟩
  obtain ⟨hle,hw⟩ := window_test (m:=u) hr hR
  refine ⟨hle.trans h,fun q hq hd => ?_⟩
  obtain ⟨A,B,ha,hb,he,hb',ha'⟩ := hw q hq hd
  exact ⟨A,B,ha,hb,he,hb',ha'.trans h⟩

/-- For a prime-power cycle only its characteristic needs a test
over the full prime-power ring. The factor tests at all other primes
use residue fields even when u contains repeated prime factors. -/
theorem cycle_level_power_join (hp : p.Prime) (hn : n = p^a) (hb : 0 < b)
    (hu : 0 < u) (hc : Nat.Coprime p u) (hr : 0 < R) (hR : R < n) :
    cycleLevel n (p^b*u) R ≤ L ↔ cycleLevel n (p^b) R ≤ L ∧ WindowTest n u R L := by
  have hm : 2 ≤ p^b := Nat.one_lt_pow hb.ne' hp.one_lt
  rcases (show 1 ≤ u from hu).eq_or_lt with h|h
  · subst u
    rw [mul_one]
    exact ⟨fun h => ⟨h,(cycle_level_iff hm hr hR).mp h |>.1,
      fun _ hq hd => (hq.not_dvd_one hd).elim⟩,And.left⟩
  letI : NeZero n := ⟨(hr.trans hR).ne'⟩
  have ht (q : ℕ) (hq : q.Prime) (hd : q ∣ n) : ¬ q^2 ∣ u := by
    rw [hn] at hd
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
    subst q
    exact fun h' => hp.coprime_iff_not_dvd.mp hc ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h')
  rw [cycle_level_coprime hm h (hc.pow_left b) hr hR,max_le_iff,
    cycle_level_field h hr hR ht,window_level_le_iff hr hR]

theorem window_cover_power_join (hp : p.Prime) (hn : n = p^a) (hb : 0 < b)
    (hu : 0 < u) (hc : Nat.Coprime p u) (hr : 0 < R) (hR : R < n) (hl : R ≤ L) :
    WindowCover n (p^b*u) L R ↔ cycleLevel n (p^b) R ≤ L ∧ WindowTest n u R L := by
  have hm : 2 ≤ p^b := Nat.one_lt_pow hb.ne' hp.one_lt
  rw [← cycle_level_power_join hp hn hb hu hc hr hR,
    cycle_level_iff (hm.trans (Nat.le_mul_of_pos_right _ hu)) hr hR,and_iff_right hl]

/-- For a prime cycle the remaining factor tests reduce to modular powers. -/
theorem cycle_level_prime_join (hp : p.Prime) (hb : 0 < b) (hu : 2 ≤ u)
    (hc : Nat.Coprime p u) (hr : 0 < R) (hR : R < p) :
    cycleLevel p (p^b*u) R ≤ L ↔ cycleLevel p (p^b) R ≤ L ∧ ReturnTest p u R L := by
  rw [cycle_level_power_join hp (pow_one p).symm hb (by omega) hc hr hR,
    window_returns hp hu hR]

end TongWorld.ArithmeticCuts
