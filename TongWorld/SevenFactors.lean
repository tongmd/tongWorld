import TongWorld.SevenRoot
import TongWorld.SevenCompanion

/-! # Factoring the period of the seven-label spike modulo the correction modulus -/

namespace TongWorld.ArithmeticCuts

private lemma seven_representative {m : ℕ} [NeZero m] (x : ZMod m) (t : ℕ) :
    ∃ a : ℕ, t < a ∧ (a : ZMod m) = x := by
  refine ⟨x.val + m*(t+1), ?_, ?_⟩
  · have := Nat.le_mul_of_pos_left (t+1) (NeZero.pos m)
    omega
  · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]

/-- For a root x of the real cyclotomic cubic the three quadratic factors have
parameters x, x²−2 and 1−x−x². The last factor is multiplied by the first difference. -/
private lemma seven_spike_factorization {m : ℕ}
    (x : ZMod m) (hx : x^3+x^2-2*x-1 = 0) (a b c : ℕ)
    (ha : (a : ZMod m) = x) (hb : (b : ZMod m) = x^2-2) (hc : (c : ZMod m) = 1-x-x^2)
    (k : ℕ) : (m:ℤ) ∣ seqQuad a (seqQuad b (seqCube c (cycleSpike 7))) k := by
  have hp : cycleSpike 7 (k+7) = cycleSpike 7 k := by
    simp only [cycleSpike, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [seqQuad, seqCube, Nat.add_assoc, Nat.reduceAdd, hp, Int.cast_sub,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, ha, hb, hc]
  linear_combination (x * (cycleSpike 7 (k+2) - (cycleSpike 7 (k+5) : ZMod m)) +
    (x^2+x-1) * (cycleSpike 7 (k+4) - (cycleSpike 7 (k+3) : ZMod m))) * hx

/-- Choose strictly increasing integral representatives for the complementary factors.
Their reductions may coincide, including at the ramified prime seven. -/
theorem seven_factors {m : ℕ} (hm : 2 ≤ m) (h7 : ¬ 49 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 7 → p%7 = 1 ∨ p%7 = 6) :
    ∃ a b c : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ k : ℕ, (m:ℤ) ∣ seqQuad a (seqQuad b (seqCube c (cycleSpike 7))) k := by
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨u,hu⟩ := seven_root hm h7 hg
  let x := (u : ZMod m)
  have hx : x^3+x^2-2*x-1 = 0 := by
    simpa only [x, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hu
  obtain ⟨a,h₁,ha⟩ := seven_representative x 2
  obtain ⟨b,h₂,hb⟩ := seven_representative (x^2-2) a
  obtain ⟨c,h₃,hc⟩ := seven_representative (1-x-x^2) b
  exact ⟨a,b,c,h₁,by omega,by omega,h₂.ne,(h₂.trans h₃).ne,h₃.ne,
    seven_spike_factorization x hx a b c ha hb hc⟩

end TongWorld.ArithmeticCuts
