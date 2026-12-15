import TongWorld.TensorRounding

/-! # Uniform cost of a common tensor at high rank

A single separating cut supplies the integral lower bound. Rounding to
a signed unit modulo the modulus gives an additive error smaller than
one modulus, even if the denominator must be coprime to it.
-/

namespace TongWorld.ArithmeticCuts
open Filter Topology
open scoped Classical

theorem tensor_high_rank_bounds {V I : Type*} {A : V → Type*}
    [Fintype V] [∀ v, Fintype (A v)] [Fintype I] {s R m : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (C : V → Prop) (hc : Separates e C)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R) (he : 0 < ε) (restrict : Bool) :
    let u := Real.sqrt ((s : ℝ) / Fintype.card I) / ε
    let D := tensorMinimum (supportTensor e) P m ε restrict
    u ≤ (D : ℝ) ∧ (D : ℝ) < u + m := by
  let k := roundedBudget m s (Fintype.card I) ε false
  let S := {d : ℕ | TensorFeasible (supportTensor e) P m d ε ∧
    (restrict = true → Nat.Coprime d m)}
  have hn' : 0 < Fintype.card I := by omega
  have hk : k ∈ S := by
    obtain ⟨hd, herr, hres⟩ := roundedBudget_spec hm hs hn' he false
    have hsign : (m : ℤ) ∣ (k : ℤ) - 1 ∨ (m : ℤ) ∣ (k : ℤ) + 1 := by
      simpa [k] using hres
    obtain ⟨hd', B, G, Z, E, hZ, ha, h, hE⟩ := support_signed_upper e hn hs hr hm hd hsign herr
    exact ⟨⟨hd', B, G, Z, E, hp Z hZ, ha, h, hE⟩, fun _ => signed_coprime hsign⟩
  refine ⟨?_, (Nat.cast_le.mpr (Nat.sInf_le hk)).trans_lt (roundedBudget_lt hm hs hn' he false)⟩
  have hf := (Nat.sInf_mem (show S.Nonempty from ⟨k, hk⟩)).1
  have hd : 0 < sInf S := hf.1
  have hlo := identity_integral_lower hm (tensor_identity_lower e C hc P hz hn hs hf)
  have hsub : (Fintype.card I : ℝ) - R = s := by rw [hn, Nat.cast_add, add_sub_cancel_right]
  rw [Fintype.card_fin, ← hn, hsub, div_le_iff₀ (by positivity)] at hlo
  change Real.sqrt ((s : ℝ) / Fintype.card I) / ε ≤ (sInf S : ℕ)
  rw [div_le_iff₀ he, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact hlo.trans_eq (by ring)

/-- The alphabets, support, cut, output constraint and denominator convention
may all vary with the index. The scale need only dominate the modulus. -/
theorem tensor_high_rank_varying {V : ℕ → Type*} {I : ℕ → Type*}
    {A : ∀ n, V n → Type*} [∀ n, Fintype (V n)] [∀ n v, Fintype (A n v)]
    [∀ n, Fintype (I n)] (e : ∀ n, I n ↪ Entries (A n)) (C : ∀ n, V n → Prop)
    (s R m : ℕ → ℕ) (ε : ℕ → ℝ) (P : ∀ n, (Entries (A n) → ℝ) → Prop)
    (hc : ∀ᶠ n in atTop, Separates (e n) (C n))
    (hn : ∀ᶠ n in atTop, Fintype.card (I n) = s n + R n)
    (hs : ∀ᶠ n in atTop, 0 < s n) (hr : ∀ᶠ n in atTop, s n ≤ R n)
    (hm : ∀ᶠ n in atTop, 2 ≤ m n) (he : ∀ᶠ n in atTop, 0 < ε n)
    (hp : ∀ᶠ n in atTop, ∀ Z, CPBound (R n) Z → P n Z)
    (hz : ∀ᶠ n in atTop, ∀ Z, P n Z → (tabulate (C n) Z).rank ≤ R n)
    (hrel : Tendsto (fun n => (m n : ℝ) / (Real.sqrt ((s n : ℝ) / Fintype.card (I n)) / ε n))
      atTop (𝓝 0)) (restrict : ℕ → Bool) :
    Tendsto (fun n => (tensorMinimum (supportTensor (e n)) (P n) (m n) (ε n) (restrict n) : ℝ) /
      (Real.sqrt ((s n : ℝ) / Fintype.card (I n)) / ε n)) atTop (𝓝 1) := by
  let u (n : ℕ) := Real.sqrt ((s n : ℝ) / Fintype.card (I n)) / ε n
  let D (n : ℕ) := (tensorMinimum (supportTensor (e n)) (P n) (m n) (ε n) (restrict n) : ℝ)
  have hb : ∀ᶠ n in atTop, 1 ≤ D n / u n ∧ D n / u n ≤ 1 + m n / u n := by
    filter_upwards [hc, hn, hs, hr, hm, he, hp, hz] with n hc' hn' hs' hr' hm' he' hp' hz'
    have hu : 0 < u n := by unfold u; rw [hn']; positivity
    obtain ⟨hlo, hhi⟩ := tensor_high_rank_bounds (e n) (C n) hc' hn' hs' hr' hm'
      (P n) hp' hz' he' (restrict n)
    refine ⟨(one_le_div hu).mpr hlo, (div_le_div_of_nonneg_right hhi.le hu.le).trans_eq ?_⟩
    change (u n + m n) / u n = _
    rw [add_div, div_self hu.ne']
  have ht := hrel.const_add 1
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end TongWorld.ArithmeticCuts
