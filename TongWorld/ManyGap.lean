import TongWorld.PrimeGap

/-! # A quadratic energy bound from a family of separating cuts -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {s R m d q : ℕ}

/-- When every residue representative of d has magnitude at least q,
a family of at least q squared cuts forces q squared units of error
per missing rank. The occupied blocks may meet only on the support. -/
theorem many_cut_gap (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hm : Nat.Prime m) (hd : 0 < d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ (m:ℤ) ∣ (d:ℤ)-x)
    (hq : q^2 ≤ Fintype.card J) (B G : Entries A → ℤ) (Z E : Entries A → ℝ)
    (hz : ∀ j, (tabulate (C j) Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x) :
    (q:ℝ)^2 * s ≤ (d:ℝ)^2 * ∑ x, E x^2 := by
  exact prime_cut_gap e C hc hi hn hm hd hbad (by omega : q^2 ≤ 2*Fintype.card J)
    B G Z E hz ha h

end TongWorld.ArithmeticCuts
