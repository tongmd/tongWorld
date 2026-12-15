import TongWorld.MultiMerge
import TongWorld.CutIntegral

/-! # Rank monotonicity and the spacing of a nonexact grid -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I] [DecidableEq I] {m R S d : ℕ} {ε : ℝ}

/-- Padding each family of factors by zero leaves the cleared sum unchanged. -/
theorem multi_promote {D : I → I → I} (h : R ≤ S) (hf : MultiFeasible D m R d ε) :
    MultiFeasible D m S d ε := by
  obtain ⟨hd,a,b,c,A,G,E,ha,hg,hE⟩ := hf
  let e := Fin.castLEEmb h
  let pad (f : Fin R → I → ℝ) := Function.extend e f 0
  have hsum (i j k : I) :
      (∑ l, pad a l i * pad b l j * pad c l k) = ∑ l, a l i * b l j * c l k := by
    symm
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro l hl
      simp [pad,Function.extend_apply' (f := e) a 0 l hl]
    · intro l
      simp only [pad,e.injective.extend_apply]
  refine ⟨hd,pad a,pad b,pad c,A,G,E,?_,?_,hE⟩
  · exact fun i j k => (hsum i j k).trans (ha i j k)
  · intro i j k
    rw [hsum,hg]

variable [AddCommGroup I]

/-- Every translation slice pays one squared grid unit per missing dimension. -/
theorem multi_integral_energy (hm : 2 ≤ m) (hf : MultiFeasible (fun i j : I => i+j) m R d ε) :
    (Fintype.card I:ℝ) - R ≤ ((d:ℝ)*ε)^2 * Fintype.card I := by
  obtain ⟨hd,a,b,c,A,G,E,ha,h,hE⟩ := hf
  have hslice (j : I) : ((Fintype.card I:ℝ) - R)/(d:ℝ)^2 ≤ ∑ i, ∑ k, E i j k ^ 2 := by
    let L := Matrix.of fun i l => a l i * b l j
    let T := Matrix.of fun l k => c l (k+j)
    let U := Matrix.of fun i k => A i j (k+j)
    let V := Matrix.of fun i k => G i j (k+j)
    let W := Matrix.of fun i k => E i j (k+j)
    have hz : (L*T).rank ≤ R := by
      simpa only [Fintype.card_fin] using
        (Matrix.rank_mul_le_left L T).trans (Matrix.rank_le_card_width L)
    refine (identity_integral_energy hm hd U V (L*T) W hz (fun i k => ha i j (k+j)) ?_).trans_eq ?_
    · intro i k
      simpa [L,T,V,W,Matrix.mul_apply,Matrix.one_apply] using h i j (k+j)
    · exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addRight j) (fun k => E i j k ^ 2)
  have hN : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_comm (f := fun i j => ∑ k, E i j k ^ 2)] at hE
  have hall := (Finset.sum_le_sum (fun j _ => hslice j)).trans hE
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hall
  have havg : ((Fintype.card I:ℝ) - R)/(d:ℝ)^2 ≤ ε^2 * Fintype.card I := by
    apply le_of_mul_le_mul_left _ hN
    exact hall.trans_eq (by ring)
  rw [div_le_iff₀ (by positivity)] at havg
  exact havg.trans_eq (by ring)

/-- Below full rank the denominator is at least the reciprocal of the total
admissible Frobenius error. -/
theorem multi_spacing (hm : 2 ≤ m) (he : 0 < ε) (hR : R < Fintype.card I)
    (hf : MultiFeasible (fun i j : I => i+j) m R d ε) :
    1 / (Fintype.card I:ℝ) ≤ (d:ℝ)*ε := by
  have hN : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hr : (R:ℝ) + 1 ≤ Fintype.card I := by exact_mod_cast hR
  have h := (show (1:ℝ) ≤ (Fintype.card I:ℝ) - R by linarith only [hr]).trans
    (multi_integral_energy hm hf)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow,mul_pow _ (Fintype.card I:ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hN (by decide)) (sq_nonneg _))

end TongWorld.ArithmeticCuts
