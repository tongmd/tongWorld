import TongWorld.WindowLevel
import TongWorld.WindowOrder

/-! # A finite return test for all rank budgets at prime order -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- The exponent cutoff may be tested with integer modular powers alone. -/
def ReturnTest (n m R L : ℕ) : Prop :=
  R ≤ L ∧ n ≤ L+R ∧ ∀ p ∈ Finset.range (m+1), p.Prime → p ∣ m → p ≠ n →
    ∃ s ∈ Finset.range (R+1), n ≤ L+s ∧
      (p^s ≡ 1 [MOD n] ∨ (0 < s ∧ p^(s-1) ≡ 1 [MOD n]))

instance (n m R L : ℕ) : Decidable (ReturnTest n m R L) := by
  unfold ReturnTest
  infer_instance

variable {n m R L : ℕ}

private theorem window_total {p : ℕ} [Fact p.Prime]
    {A B : Polynomial (ZMod p)} (ha : A.Monic) (hb : B.Monic) (he : A*B = X^n-1) :
    A.natDegree + B.natDegree = n := by
  rw [← ha.natDegree_mul hb,he]
  simpa using (natDegree_X_pow_sub_C (n:=n) (r:=(1:ZMod p)))

theorem window_returns (hn : n.Prime) (hm : 2 ≤ m) (hR : R < n) :
    WindowTest n m R L ↔ ReturnTest n m R L := by
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,?_,?_⟩
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      letI : Fact p.Prime := ⟨hp⟩
      obtain ⟨A,B,ha,hb,he,hr',hl⟩ := h p hp hd
      have := window_total ha hb he
      omega
    intro p _ hp hd hne
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨A,B,ha,hb,he,hr',hl⟩ := h p hp hd
    have := window_total ha hb he
    exact ⟨B.natDegree,Finset.mem_range.mpr (by omega),by omega,
      (window_order hn hne _ (by omega)).mp ⟨_,_,ha,hb,he,rfl⟩⟩
  · rintro ⟨hr,hN,h⟩
    refine ⟨hr,fun p hp hd => ?_⟩
    by_cases hne : p = n
    · subst p
      letI : Fact n.Prime := ⟨hn⟩
      have hX : (X-1 : Polynomial (ZMod n)).Monic := by simpa using monic_X_sub_C (1:ZMod n)
      have dX : (X-1 : Polynomial (ZMod n)).natDegree = 1 := by
        simpa using natDegree_X_sub_C (1:ZMod n)
      refine ⟨_,_,hX.pow (n-R),hX.pow R,?_,?_,?_⟩
      · rw [← pow_add,Nat.sub_add_cancel hR.le,sub_pow_char,one_pow]
      · rw [natDegree_pow,dX,mul_one]
      · rw [natDegree_pow,dX,mul_one]
        omega
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨s,hs,hl,ho⟩ := h p (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd))) hp hd hne
    rw [Finset.mem_range] at hs
    obtain ⟨A,B,ha,hb,he,hb'⟩ := (window_order hn hne s (by omega)).mpr ho
    have := window_total ha hb he
    exact ⟨_,_,ha,hb,he,by omega,by omega⟩

/-- The case of repeated characteristic is separate. In all other
cases the smallest passing bound is the numerator of the exponent. -/
theorem prime_level_le (hn : n.Prime) (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    primeLevel n m R ≤ L ↔ if n^2 ∣ m then n-1 ≤ L else ReturnTest n m R L := by
  unfold primeLevel
  split_ifs
  · rfl
  rw [← window_returns hn hm hR]
  refine ⟨fun h => ?_,window_least⟩
  obtain ⟨hle,hh⟩ := window_test (m:=m) hr hR
  refine ⟨hle.trans h,fun p hp hd => ?_⟩
  obtain ⟨A,B,ha,hb,he,hbr,hal⟩ := hh p hp hd
  exact ⟨A,B,ha,hb,he,hbr,hal.trans h⟩

end TongWorld.ArithmeticCuts
