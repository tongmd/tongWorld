import TongWorld.NeighborFactors
import TongWorld.SplitUpper

/-! # Mixed signed residues on disjoint triples of support points -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- Each of s triples contributes two CP terms and two unit residuals
after clearing denominators. All other support points are exact. -/
theorem mixed_upper {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] {s R m d : ℕ} {ε : ℝ} (e : I ↪ Entries A)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : 2*s ≤ R)
    (hm : 2 ≤ m) (hd : 0 < d) (hl : m ∣ Nat.lcm (d-1) (d+1))
    (herr : 2*(s:ℝ)/(d:ℝ)^2 ≤ ε^2 * Fintype.card I) :
    TensorFeasible (supportTensor e) (CPBound R) m d ε := by
  obtain ⟨p,q,hp,hq,hmul,hpq,hpd,hqd,hp1,hq1⟩ := neighbor_factors hm hd hl
  let f : (Fin 3 × Fin s) ⊕ Fin (R-2*s) ≃ I :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hn]; omega)
  let g := f.toEmbedding.trans e
  have heq : supportTensor g = supportTensor e := by
    have hrange : Set.range g = Set.range e := f.surjective.range_comp e
    funext x
    simp only [supportTensor,hrange]
    split_ifs <;> rfl
  let b : Fin 3 → ℕ := ![p,q,d]
  let v : Fin 3 → ℕ := ![d-1,d+1,d]
  let c : (Fin 3 × Fin s) ⊕ Fin (R-2*s) → ℕ :=
    Sum.elim (fun x => v x.1) (fun _ => d)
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
  have hc (j : Fin 3) : ∃ k : Fin R ↪ (Fin 3 × Fin s) ⊕ Fin (R-2*s),
      ∀ i, i ∉ Set.range k → b j ∣ c i := by
    let a : Fin R ≃ (Fin 2 × Fin s) ⊕ Fin (R-2*s) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; omega)
    let w := (j.succAboveEmb.prodMap (Function.Embedding.refl (Fin s))).sumMap
      (Function.Embedding.refl (Fin (R-2*s)))
    refine ⟨a.toEmbedding.trans w,?_⟩
    rintro (⟨i,t⟩|t) hi
    · have hij : i = j := by
        by_contra hne
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hne
        refine hi ⟨a.symm (.inl (k,t)),?_⟩
        change w (a (a.symm (.inl (k,t)))) = _
        rw [a.apply_symm_apply,← hk]
        rfl
      change b j ∣ v i
      rw [hij]
      fin_cases j
      · exact hp1
      · exact hq1
      · exact dvd_refl d
    · refine (hi ⟨a.symm (.inr t),?_⟩).elim
      change w (a (a.symm (.inr t))) = _
      rw [a.apply_symm_apply]
      rfl
  obtain ⟨B,hB,hdiv⟩ := tensor_crt g b hb hpair c hc
  have hprod : ∏ j, b j = p*q*d := Fin.prod_univ_three b
  rw [hprod,hmul] at hdiv
  choose z hz using hdiv
  let E (x : Entries A) := supportTensor g x - (onSupport g c x : ℝ) / d
  have hd' : (d : ℝ) ≠ 0 := by positivity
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
  · rw [support_energy,Fintype.card_congr f]
    have hsum : (∑ x, E x ^ 2) = ∑ i, (1 - (c i : ℝ) / d)^2 := by
      symm
      refine Fintype.sum_of_injective g g.injective _ _ ?_ ?_
      · intro x hx
        simp only [E,supportTensor,onSupport,if_neg hx,dif_neg hx,Nat.cast_zero,
          zero_div,sub_self,zero_pow (by decide : 2 ≠ 0)]
      · intro i
        have hmem : g i ∈ Set.range g := ⟨i,rfl⟩
        simp only [E,supportTensor,if_pos hmem,onSupport_at]
    have htriple : (∑ j, (1 - (v j:ℝ)/d)^2) = 2/(d:ℝ)^2 := by
      rw [Fin.sum_univ_three]
      change (1 - (↑(d-1 : ℕ) : ℝ)/d)^2 + (1 - (↑(d+1 : ℕ) : ℝ)/d)^2 +
        (1 - (d : ℝ)/d)^2 = _
      rw [Nat.cast_sub hd,Nat.cast_add,Nat.cast_one,div_self hd']
      field_simp
      ring
    rw [hsum,Fintype.sum_sum_type,Fintype.sum_prod_type_right]
    simp only [c,Sum.elim_inl,Sum.elim_inr,htriple,div_self hd',sub_self,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
    have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
    calc
      _ ≤ ∑ _ : Fin s, ε^2 * Fintype.card I / s := by
        refine Finset.sum_le_sum fun _ _ => (le_div_iff₀ hs').mpr ?_
        exact le_trans (le_of_eq (by ring)) herr
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,
          div_mul_cancel₀ _ hs'.ne']

end TongWorld.ArithmeticCuts
