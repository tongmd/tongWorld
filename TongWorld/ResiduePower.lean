import TongWorld.ResidueOdd
import TongWorld.ResidueProduct
import TongWorld.ResidueObstruction

/-! # High ranks at an odd correction prime -/

namespace TongWorld.ArithmeticCuts

variable {p t n v R M r : ℕ} [NeZero n]

/-- Write n as p^t times its prime-to-p part v. At most v missing
products cost only the spacing exponent, in every denominator class. -/
theorem residue_high_growth (hp : p.Prime) (ho : 2 < p) (ht : 0 < t)
    (he : n = p^t*v) (hc : Nat.Coprime p v) (hr : 0 < R) (hR : R < n)
    (hv : n-v ≤ R) (hM : 0 < M) (r : ℕ) : ClassGrowth n p R M r R := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero v := ⟨(Nat.pos_of_mul_pos_left (show 0 < p^t*v by
    rw [← he]; exact NeZero.pos n)).ne'⟩
  refine residue_product_spacing hp.two_le hr hR hM he (hc.pow_left t) ?_
    (residue_power_lift hp ho ht rfl)
  rwa [Nat.mul_sub,Nat.mul_one,Nat.mul_comm v,← he]

/-- At prime power order both factors of any splitting cannot have
proper degree, even though all classes attain the spacing bound. -/
theorem residue_power_separation (hp : p.Prime) (ho : 2 < p) (ht : 0 < t)
    (hn : n = p^t) (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p (n-1) M r (n-1) ∧
      ∀ d L R : ℕ, ¬ p ∣ d → L < n → R < n → ¬ SplitCover n p L R d := by
  have h : 1 < n := hn.symm ▸ Nat.one_lt_pow ht.ne' hp.one_lt
  exact ⟨residue_spacing hp.two_le (by omega) (by omega) hM (residue_power_lift hp ho ht hn),
    fun _ _ _ => split_power_obstruction hp hn dvd_rfl⟩

end TongWorld.ArithmeticCuts
