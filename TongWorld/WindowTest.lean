import TongWorld.WindowPower
import TongWorld.WindowGlue
import TongWorld.PrimeSlices

/-! # A local degree test for cyclic addition tensors -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- At each prime of m one may select a different factorization.
The complementary degrees must fit the same two budgets. -/
def WindowTest (n m R L : ℕ) : Prop :=
  R ≤ L ∧ ∀ p : ℕ, p.Prime → p ∣ m →
    ∃ A B : Polynomial (ZMod p), A.Monic ∧ B.Monic ∧ A*B = X^n-1 ∧
      B.natDegree ≤ R ∧ A.natDegree ≤ L

noncomputable def windowLevel (n m R : ℕ) : ℕ :=
  sInf {L | WindowTest n m R L}

variable {n m R L : ℕ}

theorem window_least (h : WindowTest n m R L) : windowLevel n m R ≤ L :=
  Nat.sInf_le (s:={l | WindowTest n m R l}) h

/-- The linear factor is available over every characteristic. -/
theorem window_linear (hr : 0 < R) (hR : R < n) :
    WindowTest n m R (n-1) := by
  refine ⟨by omega,fun p hp _ => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  let A := ∑ i ∈ Finset.range n, (X : Polynomial (ZMod p))^i
  have ha : A.Monic := monic_geom_sum_X (by omega)
  have hb : (X-1 : Polynomial (ZMod p)).Monic := by simpa using monic_X_sub_C (1:ZMod p)
  have hd : (X-1 : Polynomial (ZMod p)).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1:ZMod p)
  have he : A*(X-1) = X^n-1 := geom_sum_mul X n
  refine ⟨_,_,ha,hb,he,hd.le.trans hr,?_⟩
  have hh := ha.natDegree_mul hb
  have hv : (X^n-1 : Polynomial (ZMod p)).natDegree = n := by
    simpa using (natDegree_X_pow_sub_C (n:=n) (r:=(1:ZMod p)))
  rw [he,hv,hd] at hh
  omega

theorem window_test (hr : 0 < R) (hR : R < n) :
    WindowTest n m R (windowLevel n m R) :=
  Nat.sInf_mem (s:={l | WindowTest n m R l}) ⟨_,window_linear hr hR⟩

/-- The only prime powers that need a separable lift are those
of exponent at least two. -/
theorem window_test_cover (hn : 0 < n) (hm : 2 ≤ m)
    (hc : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p^2 ∣ m)
    (h : WindowTest n m R L) : WindowCover n m L R := by
  refine window_glue hm ?_
  intro p k hp hk hd
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,ha,hb,he,hbr,hal⟩ := h.2 p hp ((dvd_pow (dvd_refl p) hk.ne').trans hd)
  by_cases h1 : k = 1
  · rw [h1,pow_one]
    exact window_pad hp.two_le A B ha hal hb hbr he
  have hne : ¬ p ∣ n := fun hpn => hc p hp hpn
    ((pow_dvd_pow p (show 2 ≤ k by omega)).trans hd)
  obtain ⟨P,Q,hP,hPA,hQ,hQB,hPQ⟩ := window_power hk hn hne A B ha hb he
  exact window_pad (Nat.one_lt_pow hk.ne' hp.one_lt) P Q hP (hPA.le.trans hal)
    hQ (hQB.le.trans hbr) hPQ

end TongWorld.ArithmeticCuts
