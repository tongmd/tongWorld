import TongWorld.OddRecords

/-! # Prescribed degrees in a reciprocal splitting of an odd cycle -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- Select floor(R/2) reciprocal pairs. For odd R include the linear
factor in Q, otherwise put it in the complementary factor P. -/
theorem window_pairs {r m R : ℕ} (hm : 2 ≤ m) (hs : OddSplit r m) (hR : R ≤ 2*r+1) :
    ∃ P Q : Polynomial (ZMod m), P.Monic ∧ P.natDegree = 2*r+1-R ∧
      Q.Monic ∧ Q.natDegree = R ∧ P*Q = X^(2*r+1)-1 := by
  letI : Fact (1 < m) := ⟨hm⟩
  obtain ⟨a,ha⟩ := hs
  let f : Fin r → Polynomial (ZMod m) := fun i => X^2 - C (a i)*X + 1
  have hd (i : Fin r) : (f i).natDegree = 2 := by
    have he : f i = C 1 * X^2 + C (-a i)*X + C 1 := by
      unfold f
      rw [_root_.map_one,map_neg]
      ring
    rw [he]
    exact natDegree_quadratic one_ne_zero
  have hmon (i : Fin r) : (f i).Monic := by
    rw [Monic.def,← coeff_natDegree,hd]
    simp [f,coeff_X_pow,coeff_mul_X,coeff_C,coeff_one]
  have hprod (t : Finset (Fin r)) :
      (∏ i ∈ t, f i).Monic ∧ (∏ i ∈ t, f i).natDegree = 2*t.card := by
    refine ⟨monic_prod_of_monic _ _ (fun i _ => hmon i),?_⟩
    rw [natDegree_prod_of_monic _ _ (fun i _ => hmon i)]
    simp only [hd,Finset.sum_const,smul_eq_mul,Nat.mul_comm t.card]
  let s := Finset.univ.map (Fin.castLEEmb (by omega : R/2 ≤ r))
  have hcard : s.card = R/2 := by rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  obtain ⟨h1,d1⟩ := hprod s
  obtain ⟨h2,d2⟩ := hprod sᶜ
  rw [hcard] at d1
  rw [Finset.card_compl,Fintype.card_fin,hcard] at d2
  have hl : (X-1 : Polynomial (ZMod m)).Monic := by simpa using monic_X_sub_C (1:ZMod m)
  have dl : (X-1 : Polynomial (ZMod m)).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ZMod m)
  change X^(2*r+1)-1 = (X-1) * ∏ i, f i at ha
  rw [← Finset.prod_mul_prod_compl s f] at ha
  by_cases he : R = 2*(R/2)
  · refine ⟨_,_,hl.mul h2,?_,h1,d1.trans he.symm,?_⟩
    · rw [hl.natDegree_mul h2,dl,d2]
      omega
    · rw [ha]
      ac_rfl
  · refine ⟨_,_,h2,?_,hl.mul h1,?_,?_⟩
    · rw [d2]
      omega
    · rw [hl.natDegree_mul h1,dl,d1]
      omega
    · rw [ha]
      ac_rfl

/-- A residue modulo eleven returning to one in at most four steps
already squares to one. -/
private theorem eleven_return (p j : ℕ) (hj : 0 < j) (hj' : j ≤ 4)
    (h : p^j ≡ 1 [MOD 11]) : p^2 ≡ 1 [MOD 11] := by
  have ht : ∀ u : Fin 11, ∀ k : Fin 5, 0 < k.val →
      u.val^k.val % 11 = 1 → u.val^2 % 11 = 1 := by decide
  change p^j % 11 = 1 at h
  change p^2 % 11 = 1
  rw [Nat.pow_mod] at h ⊢
  exact ht ⟨p % 11,Nat.mod_lt _ (by decide)⟩ ⟨j,by omega⟩ hj h

/-- At order eleven the same prime obstruction governs ranks two to four. -/
theorem eleven_small_obstruction {m R : ℕ} (h2 : 2 ≤ R) (hR : R ≤ 4) :
    primeObstruction 11 m R ↔ primeObstruction 11 m 2 := by
  constructor
  · rintro (h | ⟨p,hp,hd,hne,h⟩)
    · exact .inl h
    exact .inr ⟨p,hp,hd,hne,fun j hj hj' => h j hj (hj'.trans h2)⟩
  · rintro (h | ⟨p,hp,hd,hne,h⟩)
    · exact .inl h
    exact .inr ⟨p,hp,hd,hne,fun j hj hj' hr =>
      h 2 (by decide) le_rfl (eleven_return p j hj (hj'.trans hR) hr)⟩

end TongWorld.ArithmeticCuts
