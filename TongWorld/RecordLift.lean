import TongWorld.MergePrecision

/-! # Lifting the translated column to one product on all triples -/

namespace TongWorld.ArithmeticCuts

private theorem lift_two {M D : ℤ} (hc : IsCoprime M D) (a b : ℤ) :
    ∃ v : ℤ, v ≡ a [ZMOD M] ∧ v ≡ b [ZMOD D] := by
  obtain ⟨s,t,h⟩ := hc
  refine ⟨a + s*M*(b-a), Int.modEq_iff_dvd.mpr ⟨-s*(b-a),by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨t*(b-a),?_⟩⟩
  linear_combination (a-b)*h

variable {I : Type*} [AddCommGroup I] [DecidableEq I]

/-- Modulo mb the numerator is constant. Modulo D the desired column
changes by a scalar under translation. The factors can be lifted separately. -/
theorem translated_lift {m b D : ℤ} (hc : IsCoprime (m*b) D) (z : ℤ) (r q : I → ℤ)
    (hr : ∀ i, m*b ∣ (if i=0 then D else 0) - r i)
    (hq : ∀ i g, D ∣ r (i+g) - q g*r i) :
    ∃ u v w : I → ℤ, (∀ g, ∃ l : ℤ, ∀ i, u (i+g) ≡ l * u i [ZMOD m*b*D]) ∧
      ∀ i j k, m*b*D ∣
      b*((if i+j=k then D else 0)-r (i+j-k))+z*D - u i*v j*w k := by
  choose u hu using fun i => lift_two hc (z*D) (-b*r i)
  choose v hv using fun j => lift_two hc 1 (q j)
  choose w hw using fun k => lift_two hc 1 (q (-k))
  refine ⟨u,v,w,?_,fun i j k => hc.mul_dvd ?_ ?_⟩
  · intro g
    refine ⟨v g,fun i => Int.modEq_iff_dvd.mpr (hc.mul_dvd ?_ ?_)⟩
    · exact ((hu (i+g)).1.trans (by simpa using ((hv g).1.mul (hu i).1).symm)).dvd
    · have ht : -b*r (i+g) ≡ q g * (-b*r i) [ZMOD D] := by
        have hh := (Int.modEq_iff_dvd.mpr (hq i g)).symm.mul_left (-b)
        rwa [mul_left_comm (-b) (q g)] at hh
      exact ((hu (i+g)).2.trans (ht.trans ((hv g).2.mul (hu i).2).symm)).dvd
  · have h1 : m*b ∣ z*D - u i*v j*w k := by
      simpa using (((hu i).1.mul (hv j).1).mul (hw k).1).dvd
    rw [add_sub_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (by simpa only [sub_eq_zero] using hr (i+j-k)) _) h1
  · have h1 := (((hu i).2.mul (hv j).2).mul (hw k).2).dvd
    have h2 := hq i j
    have h3 := hq (i+j) (-k)
    obtain ⟨a,ha⟩ := h1
    obtain ⟨s,hs⟩ := h2
    obtain ⟨t,ht⟩ := h3
    rw [sub_eq_add_neg (i+j) k,show (if i+j=k then D else 0) =
      (if i+j=k then 1 else 0)*D by split <;> simp]
    refine ⟨a + b*(if i+j=k then 1 else 0) + z - b*t - b*q (-k)*s,?_⟩
    linear_combination ha - b * ht - b*q (-k) * hs

theorem record_lift {m b D : ℤ} (hc : IsCoprime (m*b) D) (z : ℤ) (r q : I → ℤ)
    (hr : ∀ i, m*b ∣ (if i=0 then D else 0) - r i)
    (hq : ∀ i g, D ∣ r (i+g) - q g*r i) :
    ∃ u v w : I → ℤ, ∀ i j k, m*b*D ∣
      b*((if i+j=k then D else 0)-r (i+j-k))+z*D - u i*v j*w k := by
  obtain ⟨u,v,w,_,h⟩ := translated_lift hc z r q hr hq
  exact ⟨u,v,w,h⟩

private theorem signed_fraction {b : ℕ} {D : ℤ} (hb : 0 < b) (hd : D ≠ 0) (a : ℤ) :
    (a:ℝ)/((b:ℝ)*D) = ((D.sign*a:ℤ):ℝ)/(↑(b*D.natAbs:ℕ):ℝ) := by
  have hs : (D.sign:ℝ)*D = (D.natAbs:ℝ) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℝ) (Int.sign_mul_self (i := D))
  rw [Int.cast_mul,Nat.cast_mul]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← hs]
  ring


/-- Translating one index of the integral numerator acts by a scalar
modulo the product of the modulus and the clearing denominator. -/
def TranslatedGrid (I : Type*) [AddCommGroup I] [DecidableEq I] [Fintype I]
    (m d : ℕ) (ε : ℝ) : Prop :=
  0 < d ∧ ∃ (a b c : I → ℝ) (A G : I → I → I → ℤ) (E : I → I → I → ℝ),
    (∀ i j k, a i * b j * c k = (A i j k:ℝ)/d) ∧
    (∀ i j k, a i * b j * c k + (m:ℝ)*G i j k + E i j k =
      if i+j = k then 1 else 0) ∧
    (∀ g, ∃ l : ℤ, ∀ i j k, A (i+g) j k ≡ l * A i j k [ZMOD (m:ℤ)*d]) ∧
    (∑ i, ∑ j, ∑ k, E i j k ^ 2) ≤ ε^2 * (Fintype.card I:ℝ)^2

theorem TranslatedGrid.feasible [Fintype I] {m d : ℕ} {ε : ℝ}
    (h : TranslatedGrid I m d ε) : MergeFeasible (fun i j : I => i+j) m d ε := by
  obtain ⟨hd,a,b,c,A,G,E,ha,hg,_,he⟩ := h
  exact ⟨hd,a,b,c,A,G,E,ha,hg,he⟩

/-- The common denominator is b times the absolute determinant.
The correction may be large. The only error is the deviation of
the normalized column from z/b. -/
theorem translated_grid [Fintype I] {m b : ℕ} {D : ℤ} {ε : ℝ}
    (hc : IsCoprime ((m:ℤ)*b) D) (hb : 0 < b) (hd : D ≠ 0)
    (z : ℤ) (r q : I → ℤ) (hr : ∀ i, (m:ℤ)*b ∣ (if i=0 then D else 0) - r i)
    (hq : ∀ i g, D ∣ r (i+g) - q g*r i)
    (he : ∀ i, (Fintype.card I:ℝ)*|(r i:ℝ)/D - (z:ℝ)/b| ≤ ε) :
    TranslatedGrid I m (b*D.natAbs) ε := by
  obtain ⟨u,v,w,hshift,h⟩ := translated_lift hc z r q hr hq
  choose G hG using h
  let E (i j k : I) := (r (i+j-k):ℝ)/D - (z:ℝ)/b
  refine ⟨Nat.mul_pos hb (Int.natAbs_pos.mpr hd),fun i => u i,fun j => v j,
    fun k => (w k:ℝ)/((b:ℝ)*D),fun i j k => D.sign*(u i*v j*w k), G,E,?_,?_,?_,?_⟩
  · intro i j k
    rw [← signed_fraction hb hd,← mul_div_assoc,Int.cast_mul,Int.cast_mul]
  · intro i j k
    have h' := congrArg (Int.cast : ℤ → ℝ) (hG i j k)
    simp only [Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_add,Int.cast_mul,
      Int.cast_natCast] at h'
    dsimp only [E]
    field_simp
    by_cases h : i+j=k <;> simp only [h,if_true,if_false] at h' ⊢ <;>
      linear_combination -((b:ℝ)*D)*h'
  · intro g
    obtain ⟨l,hl⟩ := hshift g
    refine ⟨l,fun i j k => ?_⟩
    have hh := (((hl i).mul_right (v j)).mul_right (w k)).mul_left D.sign
    rw [mul_assoc l, mul_assoc l, mul_left_comm D.sign l] at hh
    rw [Int.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs] at hh ⊢
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_assoc] using hh
  · have hn : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    have hle (i j k : I) : E i j k ^ 2 ≤ ε^2/(Fintype.card I:ℝ) := by
      apply (le_div_iff₀ (by linarith : 0 < (Fintype.card I:ℝ))).mpr
      have h1 : (Fintype.card I:ℝ)*|E i j k| ≤ ε := he _
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow,sq_abs] at h2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (by nlinarith only [hn] :
        (Fintype.card I:ℝ) ≤ (Fintype.card I:ℝ)^2) (sq_nonneg _)).trans h2
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun k _ => hle i j k)))).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
    ring

theorem record_lift_feasible [Fintype I] {m b : ℕ} {D : ℤ} {ε : ℝ}
    (hc : IsCoprime ((m:ℤ)*b) D) (hb : 0 < b) (hd : D ≠ 0)
    (z : ℤ) (r q : I → ℤ) (hr : ∀ i, (m:ℤ)*b ∣ (if i=0 then D else 0) - r i)
    (hq : ∀ i g, D ∣ r (i+g) - q g*r i)
    (he : ∀ i, (Fintype.card I:ℝ)*|(r i:ℝ)/D - (z:ℝ)/b| ≤ ε) :
    MergeFeasible (fun i j : I => i+j) m (b*D.natAbs) ε :=
  (translated_grid hc hb hd z r q hr hq he).feasible

end TongWorld.ArithmeticCuts
