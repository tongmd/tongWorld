import TongWorld.CleanCapacity
import TongWorld.CleanUpper

/-! # The distance to the active prime power in a cleared denominator -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- Distance of d to the nearest multiple of b. -/
def residueDistance (d b : ℕ) : ℕ := min (d % b) (b - d % b)

/-- When m is a power of p, this is the full p-part of md. -/
def activePower (m d : ℕ) : ℕ := ordProj[m.minFac] (m*d)

variable {m d b : ℕ}

theorem active_power_spec (hm : IsPrimePow m) (hd : 0 < d) :
    IsPrimePow (activePower m d) ∧ activePower m d ∣ m*d ∧
    ∀ a : ℕ, IsPrimePow a → a ∣ m*d → a ∣ activePower m d ∨ a ∣ d := by
  have hp := Nat.minFac_prime hm.ne_one
  have hne := Nat.mul_ne_zero hm.ne_zero hd.ne'
  have hdiv : m.minFac ∣ m*d := dvd_mul_of_dvd_left (Nat.minFac_dvd m) d
  refine ⟨(isPrimePow_nat_iff _).mpr ⟨_,_,hp,hp.factorization_pos_of_dvd hne hdiv,rfl⟩,
    Nat.ordProj_dvd _ _,?_⟩
  intro a ha had
  have hc : Nat.Coprime (activePower m d) (ordCompl[m.minFac] (m*d)) :=
    (Nat.coprime_ordCompl hp hne).pow_left _
  have h := (hc.isPrimePow_dvd_mul ha).mp (by
    unfold activePower
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact had)
  have hcmp : ordCompl[m.minFac] m = 1 := by
    rw [hm.minFac_pow_factorization_eq, Nat.div_self hm.pos]
  rw [Nat.ordCompl_mul, hcmp, one_mul] at h
  exact h.imp_right (fun hx => hx.trans (Nat.ordCompl_dvd _ _))

theorem nearest_multiple (d : ℕ) (hb : 0 < b) :
    ∃ c : ℕ, b ∣ c ∧ c ≤ 2*d ∧ ((d:ℤ)-c).natAbs = residueDistance d b := by
  have ht := Nat.mod_lt d hb
  have he := Nat.mod_add_div d b
  unfold residueDistance
  by_cases h : d%b ≤ b-d%b
  · rw [min_eq_left h]
    exact ⟨b*(d/b),dvd_mul_right _ _,by omega,by omega⟩
  rw [min_eq_right (le_of_not_ge h)]
  exact ⟨b*(d/b)+b,dvd_add (dvd_mul_right _ _) (dvd_refl b),by omega,by omega⟩

theorem residue_distance_lower (d : ℕ) (hb : 0 < b) (x : ℤ)
    (hx : x.natAbs < residueDistance d b) : ¬ b ∣ ((d:ℤ)-x).natAbs := by
  intro hdiv
  have ha : (b:ℤ) ∣ (d:ℤ)-x := by simpa using Int.natCast_dvd_natCast.mpr hdiv
  have he : (d:ℤ) = ↑(d%b) + (b:ℤ)*↑(d/b) := by exact_mod_cast (Nat.mod_add_div d b).symm
  have hr : (b:ℤ) ∣ (↑(d%b):ℤ)-x := by
    rw [he,add_sub_right_comm] at ha
    exact (dvd_add_left (dvd_mul_right _ _)).mp ha
  unfold residueDistance at hx
  have hlt := Nat.mod_lt d hb
  have habs : |(↑(d%b):ℤ)-x| < (b:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
  have := Int.eq_zero_of_abs_lt_dvd hr habs
  omega

/-- Charge s support entries at the nearest multiple of the chosen modulus.
All other prime powers must already divide d or that modulus. -/
theorem distance_upper {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] {s R : ℕ} {ε : ℝ} (e : I ↪ Entries A) (hn : Fintype.card I = s+R)
    (hr : s ≤ R) (hm : 2 ≤ m) (hd : 0 < d) (hb : 0 < b)
    (hcover : ∀ a : ℕ, IsPrimePow a → a ∣ m*d → a ∣ b ∨ a ∣ d)
    (herr : (residueDistance d b:ℝ)^2*s ≤ (d:ℝ)^2*(ε^2*Fintype.card I)) :
    TensorFeasible (supportTensor e) (CPBound R) m d ε := by
  obtain ⟨c,hc,_,hdist⟩ := nearest_multiple d hb
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (show s ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ,hn]; omega)
  let f (i : I) := if i ∈ S then c else d
  apply clean_upper e (by omega : R ≤ Fintype.card I) hm hd f
  · intro a ha had
    rcases hcover a ha had with h | h
    · have hsub : (Finset.univ.filter fun i => ¬ a ∣ f i) ⊆ Sᶜ := by
        intro i hi
        refine Finset.mem_compl.mpr fun hx => (Finset.mem_filter.mp hi).2 ?_
        simpa only [f,if_pos hx] using h.trans hc
      apply (Finset.card_le_card hsub).trans
      rw [Finset.card_compl,hs,hn]
      omega
    · have hsub : (Finset.univ.filter fun i => ¬ a ∣ f i) ⊆ S := by
        intro i hi
        by_contra hx
        apply (Finset.mem_filter.mp hi).2
        simpa only [f,if_neg hx] using h
      exact (Finset.card_le_card hsub).trans (hs.le.trans hr)
  · have he : ((d:ℝ)-c)^2 = (residueDistance d b:ℝ)^2 := by
      rw [← hdist,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sq_abs]
    have hf (i : I) : ((d:ℝ)-f i)^2 = if i ∈ S then (residueDistance d b:ℝ)^2 else 0 := by
      by_cases hi : i ∈ S <;> simp [f,hi,he]
    simp only [hf,← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,hs,nsmul_eq_mul]
    exact (mul_comm _ _).trans_le herr

end TongWorld.ArithmeticCuts
