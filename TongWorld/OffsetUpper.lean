import TongWorld.TensorSignedUpper
import TongWorld.NeighborFactors
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Support approximations at arbitrary offsets from a multiple of the modulus -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- A prime power contained in the lcm of the two neighbors lies
entirely in one of them. This includes the case d = 1. -/
theorem prime_power_sign {m d : ℕ} (hm : IsPrimePow m) (hd : 0 < d)
    (hl : m ∣ Nat.lcm (d-1) (d+1)) :
    (m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1 := by
  obtain ⟨p,q,hpq,hcop,hp,hq⟩ := coprime_factors_of_dvd_lcm hl
  rcases (hcop.isPrimePow_dvd_mul hm).mp (dvd_of_eq hpq.symm) with h | h
  · left
    simpa only [Nat.cast_sub hd, Nat.cast_one] using Int.natCast_dvd_natCast.mpr (h.trans hp)
  · right
    exact_mod_cast h.trans hq

/-- Put numerator q on the first s support words and d on the other R.
The square of the offset allows q on either side of d. -/
theorem support_offset_upper {V I : Type*} {A : V → Type*}
    [Fintype V] [∀ v, Fintype (A v)] [Fintype I] {s R m d q : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (hn : Fintype.card I = s + R)
    (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m) (hd : 0 < d)
    (hcop : Nat.Coprime m d) (hq : m ∣ q)
    (herr : (s:ℝ) * ((d:ℝ)-q)^2 / (d:ℝ)^2 ≤ ε^2 * Fintype.card I) :
    TensorFeasible (supportTensor e) (CPBound R) m d ε := by
  let f : Fin s ⊕ Fin R ≃ I := Fintype.equivOfCardEq (by simp [hn])
  let g := f.toEmbedding.trans e
  have heq : supportTensor g = supportTensor e := by
    have hrange : Set.range g = Set.range e := f.surjective.range_comp e
    funext y
    simp only [supportTensor,hrange]
    split_ifs <;> rfl
  let b : Option (Fin 1) → ℕ := fun j => j.elim m (fun _ => d)
  have hb : ∀ j, 0 < b j := by
    rintro (_|j)
    · exact lt_of_lt_of_le (by decide : 0 < 2) hm
    · exact hd
  have hp : Pairwise (fun i j => Nat.Coprime (b i) (b j)) :=
    cut_adjoin_modulus (fun _ : Fin 1 => d) (fun _ => hcop)
      (fun {_ _} h => (h (Subsingleton.elim _ _)).elim)
  let c : Fin s ⊕ Fin R → ℕ := Sum.elim (fun _ => q) (fun _ => d)
  have hc : ∀ j, ∃ k : Fin R ↪ Fin s ⊕ Fin R, ∀ i, i ∉ Set.range k → b j ∣ c i := by
    rintro (_|j)
    · refine ⟨⟨Sum.inr,Sum.inr_injective⟩,?_⟩
      rintro (i|i) hi
      · exact hq
      · exact (hi ⟨i,rfl⟩).elim
    · let a : Fin R ≃ Fin s ⊕ Fin (R-s) :=
        (finCongr (show R = s + (R-s) by omega)).trans finSumFinEquiv.symm
      have hpad : R - s < R := Nat.sub_lt (hs.trans_le hr) hs
      let u := (Function.Embedding.refl (Fin s)).sumMap (Fin.castLEEmb hpad.le)
      refine ⟨a.toEmbedding.trans u,?_⟩
      rintro (i|i) hi
      · refine (hi ⟨a.symm (.inl i),?_⟩).elim
        change u (a (a.symm (.inl i))) = _
        rw [a.apply_symm_apply]
        rfl
      · exact dvd_refl d
  obtain ⟨B,hB,hdiv⟩ := tensor_crt g b hb hp c hc
  have hprod : ∏ j, b j = m*d := by simp [Fintype.prod_option,b]
  rw [hprod] at hdiv
  choose z hz using hdiv
  let E (x : Entries A) := supportTensor g x - (onSupport g c x:ℝ)/d
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [← heq]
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
  · rw [support_energy, Fintype.card_congr f]
    refine le_trans (le_of_eq ?_) herr
    have hsum : (∑ x, E x ^ 2) = ∑ i, (1 - (c i:ℝ)/d)^2 := by
      symm
      refine Fintype.sum_of_injective g g.injective _ _ ?_ ?_
      · intro x hx
        simp only [E,supportTensor,onSupport,if_neg hx,dif_neg hx,Nat.cast_zero,zero_div,
          sub_self,zero_pow (by decide : 2 ≠ 0)]
      · intro i
        have hmem : g i ∈ Set.range g := ⟨i,rfl⟩
        simp only [E,supportTensor,if_pos hmem,onSupport_at]
    have hq' : (1 - (q:ℝ)/d)^2 = ((d:ℝ)-q)^2 / (d:ℝ)^2 := by
      rw [show (1 - (q:ℝ)/d) = ((d:ℝ) - q)/d by field_simp,div_pow]
    rw [hsum,Fintype.sum_sum_type]
    simp only [c,Sum.elim_inl,Sum.elim_inr,div_self hd',sub_self,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero, hq',Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,←mul_div_assoc]

end TongWorld.ArithmeticCuts
