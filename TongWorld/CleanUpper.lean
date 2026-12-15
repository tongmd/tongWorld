import TongWorld.TensorCRT
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Lifting a supported numerator at every prime power -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- Pad the list of labels visible at one modulus to a list of length R. -/
private theorem clean_list {I : Type*} [Fintype I] {R b : ℕ}
    (hr : R ≤ Fintype.card I) (c : I → ℕ)
    (hc : (Finset.univ.filter fun i => ¬ b ∣ c i).card ≤ R) :
    ∃ k : Fin R ↪ I, ∀ i, i ∉ Set.range k → b ∣ c i := by
  obtain ⟨S,hS,_,hs⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ _) hc (by rwa [Finset.card_univ])
  let f : Fin R ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hs])
  refine ⟨⟨fun r => (f r).val,fun _ _ h => f.injective (Subtype.ext h)⟩,?_⟩
  intro i hi
  by_contra h
  have hmem : i ∈ S := hS (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  exact hi ⟨f.symm ⟨i,hmem⟩,congrArg Subtype.val (f.apply_symm_apply ⟨i,hmem⟩)⟩

/-- Each maximal prime power dividing md may use its own set of at most
R labels. Lifting their factors together gives one CP approximation,
including when m and d have common factors. -/
theorem clean_upper {V I : Type*} {A : V → Type*}
    [Fintype V] [∀ v, Fintype (A v)] [Fintype I] {R m d : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (hr : R ≤ Fintype.card I) (hm : 2 ≤ m) (hd : 0 < d)
    (c : I → ℕ)
    (hcap : ∀ b : ℕ, IsPrimePow b → b ∣ m*d →
      (Finset.univ.filter fun i => ¬ b ∣ c i).card ≤ R)
    (herr : (∑ i, ((d:ℝ)-c i)^2) ≤ (d:ℝ)^2*(ε^2*Fintype.card I)) :
    TensorFeasible (supportTensor e) (CPBound R) m d ε := by
  let n := m*d
  have hn : n ≠ 0 := Nat.mul_ne_zero (by omega) hd.ne'
  let b (p : n.primeFactors) := p.val ^ n.factorization p.val
  have hprod : (∏ p, b p) = m*d :=
    (Finset.prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p)).trans
      (Nat.factorization_prod_pow_eq_self hn)
  have hprime (p : n.primeFactors) : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
  have hb (p : n.primeFactors) : 0 < b p := pow_pos (hprime p).pos _
  have hp : Pairwise (fun p q => Nat.Coprime (b p) (b q)) :=
    fun {p q} h => Nat.coprime_pow_primes _ _ (hprime p) (hprime q)
      (fun he => h (Subtype.ext he))
  have hc (p : n.primeFactors) : ∃ k : Fin R ↪ I, ∀ i, i ∉ Set.range k → b p ∣ c i := by
    have hpow : IsPrimePow (b p) := (isPrimePow_nat_iff _).mpr
      ⟨p.val,n.factorization p.val,hprime p,
        (hprime p).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors p.property),rfl⟩
    exact clean_list hr c (hcap _ hpow (Nat.ordProj_dvd n p.val))
  obtain ⟨B,hB,hdiv⟩ := tensor_crt e b hb hp c hc
  rw [hprod] at hdiv
  choose z hz using hdiv
  let E (x : Entries A) := supportTensor e x - (onSupport e c x:ℝ)/d
  have hd' : (d:ℝ) ≠ 0 := by positivity
  refine ⟨hd,B,fun x => -z x,fun x => (B x:ℝ)/d,E,?_,fun _ => rfl,?_,?_⟩
  · obtain ⟨a,u,h⟩ := hB
    refine ⟨fun r => a r / d,u,fun y => ?_⟩
    dsimp only at h ⊢
    rw [h y,Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  · intro x
    have h := congrArg (Int.cast : ℤ → ℝ) (hz x)
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,Nat.cast_mul] at h
    rw [Int.cast_neg]
    unfold E
    field_simp
    linarith only [h]
  · rw [support_energy]
    have hsum : (∑ x, E x ^ 2) = ∑ i, (1 - (c i:ℝ)/d)^2 := by
      symm
      refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
      · intro x hx
        simp only [E,supportTensor,onSupport,if_neg hx,dif_neg hx,Nat.cast_zero,zero_div,
          sub_self,zero_pow (by decide : 2 ≠ 0)]
      · intro i
        have hmem : e i ∈ Set.range e := ⟨i,rfl⟩
        simp only [E,supportTensor,if_pos hmem,onSupport_at]
    rw [hsum]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ)^2)
    refine le_trans (le_of_eq ?_) herr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hd']

end TongWorld.ArithmeticCuts
