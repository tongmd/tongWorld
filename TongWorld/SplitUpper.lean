import TongWorld.TensorSignedUpper

/-! # Two signed errors with different local moduli -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- For three support points and rank two, one point can be omitted at
each of the moduli p, q and d. The two nonzero errors have opposite signs. -/
theorem split_upper {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] {p q d : ℕ} {ε : ℝ} (e : I ↪ Entries A) (hn : Fintype.card I = 3)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (hpq : Nat.Coprime p q)
    (hpd : Nat.Coprime p d) (hqd : Nat.Coprime q d)
    (hp1 : p ∣ d - 1) (hq1 : q ∣ d + 1) (herr : (2:ℝ) / (d:ℝ)^2 ≤ ε^2 * 3) :
    TensorFeasible (supportTensor e) (CPBound 2) (p*q) d ε := by
  let f := (Fintype.equivFinOfCardEq hn).symm
  let g := f.toEmbedding.trans e
  have heq : supportTensor g = supportTensor e := by
    have hrange : Set.range g = Set.range e := f.surjective.range_comp e
    funext x
    simp only [supportTensor, hrange]
    split_ifs <;> rfl
  let b : Fin 3 → ℕ := ![p, q, d]
  let c : Fin 3 → ℕ := ![d-1, d+1, d]
  have hb (j : Fin 3) : 0 < b j := by
    fin_cases j
    · exact hp
    · exact hq
    · exact hd
  have hpair : Pairwise (fun i j => Nat.Coprime (b i) (b j)) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact hpq
    · exact hpd
    · exact hpq.symm
    · exact (h rfl).elim
    · exact hqd
    · exact hpd.symm
    · exact hqd.symm
    · exact (h rfl).elim
  have hc (j : Fin 3) : ∃ k : Fin 2 ↪ Fin 3, ∀ i, i ∉ Set.range k → b j ∣ c i := by
    refine ⟨j.succAboveEmb, fun i hi => ?_⟩
    have hij : i = j := by
      by_contra hne
      exact hi (Fin.exists_succAbove_eq hne)
    subst i
    fin_cases j
    · exact hp1
    · exact hq1
    · exact dvd_refl d
  obtain ⟨B, hB, hdiv⟩ := tensor_crt g b hb hpair c hc
  have hprod : ∏ j, b j = p*q*d := Fin.prod_univ_three b
  rw [hprod] at hdiv
  choose z hz using hdiv
  let E (x : Entries A) := supportTensor g x - (onSupport g c x : ℝ) / d
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [← heq]
  refine ⟨hd, B, fun x => -z x, fun x => (B x : ℝ) / d, E, ?_, fun _ => rfl, ?_, ?_⟩
  · obtain ⟨a, u, h⟩ := hB
    refine ⟨fun r => a r / d, u, fun y => ?_⟩
    dsimp only at h ⊢
    rw [h y, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  · intro x
    have h := congrArg (Int.cast : ℤ → ℝ) (hz x)
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Nat.cast_mul] at h
    rw [Int.cast_neg, Nat.cast_mul]
    unfold E
    field_simp
    linarith only [h]
  · rw [support_energy, Fintype.card_fin, Nat.cast_ofNat]
    refine le_trans (le_of_eq ?_) herr
    have hsum : (∑ x, E x ^ 2) = ∑ i, (1 - (c i : ℝ) / d)^2 := by
      symm
      refine Fintype.sum_of_injective g g.injective _ _ ?_ ?_
      · intro x hx
        simp only [E, supportTensor, onSupport, if_neg hx, dif_neg hx, Nat.cast_zero,
          zero_div, sub_self, zero_pow (by decide : 2 ≠ 0)]
      · intro i
        simp [E, supportTensor, onSupport_at]
    rw [hsum, Fin.sum_univ_three]
    change (1 - (↑(d - 1 : ℕ) : ℝ) / d)^2 + (1 - (↑(d + 1 : ℕ) : ℝ) / d)^2 +
      (1 - (d : ℝ) / d)^2 = _
    rw [Nat.cast_sub hd, Nat.cast_add, Nat.cast_one, div_self hd']
    field_simp
    ring

end TongWorld.ArithmeticCuts
