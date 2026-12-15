import TongWorld.WindowPower
import TongWorld.WindowGlue

/-! # Splitting a modular cover at a modulus coprime to the period -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- Split the constant d between the two factors of prescribed degrees. -/
def SplitCover (n g L R d : ℕ) : Prop :=
  ∃ P Q W : Polynomial (ZMod (g*d)), P.Monic ∧ P.natDegree = L ∧
    Q.Monic ∧ Q.natDegree = R ∧ X^n-1 ∣ P*W ∧ X^n-1 ∣ Q*(C (d : ZMod (g*d))-W)

variable {n g L R p k : ℕ}

/-- A field cover contains an exact factorization within the same degree bounds. -/
private theorem residue_factors [Fact p.Prime] (hn : 0 < n) (hw : WindowCover n p L R) :
    ∃ A B : Polynomial (ZMod p), A.Monic ∧ A.natDegree ≤ L ∧ B.Monic ∧
      B.natDegree ≤ R ∧ A*B = X^n-1 := by
  obtain ⟨P,Q,hp,dp,hq,dq,hd⟩ := hw
  obtain ⟨A,B,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hf : (X^n-1 : Polynomial (ZMod p)).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod p) hn.ne'
  refine ⟨normalize A,normalize B,monic_normalize (ne_zero_of_dvd_ne_zero hp.ne_zero ha),
    (natDegree_le_of_dvd (normalize_dvd_iff.mpr ha) hp.ne_zero).trans dp.le,
    monic_normalize (ne_zero_of_dvd_ne_zero hq.ne_zero hb),
    (natDegree_le_of_dvd (normalize_dvd_iff.mpr hb) hq.ne_zero).trans dq.le,?_⟩
  rw [← _root_.map_mul,← he,hf.normalize_eq_self]

/-- Lift a complementary pair locally. Separability gives a Bézout identity
over the prime power itself, before padding either degree. -/
private theorem residue_prime_power [Fact p.Prime] (hn : 0 < n) (hk : 0 < k)
    (hc : Nat.Coprime n p) (hw : WindowCover n p L R) :
    SplitCover n (p^k) L R 1 := by
  letI : Fact (1 < p^k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨A,B,ha,da,hb,db,he⟩ := residue_factors hn hw
  have hne := (Fact.out : p.Prime).coprime_iff_not_dvd.mp hc.symm
  obtain ⟨P,Q,hp,dp,hq,dq,h⟩ := window_power hk hn hne A B ha hb he
  have hu : IsUnit (n : ZMod (p^k)) := (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_right k)
  have hcop : IsCoprime P Q := by
    apply Separable.isCoprime
    rw [h]
    simpa using separable_X_pow_sub_C_unit 1 hu
  obtain ⟨U,V,huv⟩ := hcop
  unfold SplitCover
  rw [Nat.mul_one]
  simp only [Nat.cast_one,C_1]
  refine ⟨_,_,V*Q,hp.mul (monic_X_pow (L-P.natDegree)),?_,
    hq.mul (monic_X_pow (R-Q.natDegree)),?_,?_,?_⟩
  · rw [hp.natDegree_mul (monic_X_pow _),natDegree_X_pow,Nat.add_sub_of_le (dp.le.trans da)]
  · rw [hq.natDegree_mul (monic_X_pow _),natDegree_X_pow,Nat.add_sub_of_le (dq.le.trans db)]
  · rw [← h]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_left _ _)
  · rw [← h,← eq_sub_of_add_eq huv,mul_comm P Q]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_left _ _)

/-- Combine both monic factors, the splitting polynomial and the two
quotients independently using the Chinese remainder theorem. -/
private theorem residue_glue_pair {a b : ℕ} (ha : 1 < a) (hab : Nat.Coprime a b)
    (h₁ : SplitCover n a L R 1) (h₂ : SplitCover n b L R 1) :
    SplitCover n (a*b) L R 1 := by
  unfold SplitCover at h₁ h₂ ⊢
  rw [Nat.mul_one] at h₁ h₂ ⊢
  simp only [Nat.cast_one,C_1] at h₁ h₂ ⊢
  letI : Fact (1 < a) := ⟨ha⟩
  let e := ZMod.chineseRemainder hab
  let f := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
  let g := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
  have eq {x y : ZMod (a*b)} (hf : f x = f y) (hg : g x = g y) : x = y :=
    e.injective (Prod.ext hf hg)
  have lift (A : Polynomial (ZMod a)) (B : Polynomial (ZMod b)) :
      ∃ H : Polynomial (ZMod (a*b)), H.map f = A ∧ H.map g = B := by
    let d := max A.natDegree B.natDegree + 1
    let w (i : ℕ) := e.symm (A.coeff i,B.coeff i)
    have hf (i) : f (w i) = A.coeff i := congrArg Prod.fst (e.apply_symm_apply _)
    have hg (i) : g (w i) = B.coeff i := congrArg Prod.snd (e.apply_symm_apply _)
    refine ⟨∑ i ∈ Finset.range d, monomial i (w i),?_,?_⟩
    · simp only [Polynomial.map_sum,map_monomial,hf]
      exact (A.as_sum_range' d (by unfold d; omega)).symm
    · simp only [Polynomial.map_sum,map_monomial,hg]
      exact (B.as_sum_range' d (by unfold d; omega)).symm
  have lift_monic {d : ℕ} (A : Polynomial (ZMod a)) (B : Polynomial (ZMod b))
      (hA : A.Monic) (dA : A.natDegree = d) (hB : B.Monic) (dB : B.natDegree = d) :
      ∃ H : Polynomial (ZMod (a*b)), H.Monic ∧ H.natDegree = d ∧
        H.map f = A ∧ H.map g = B := by
    obtain ⟨H,hf,hg⟩ := lift A B
    have hd : H.natDegree ≤ d := by
      refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => eq ?_ ?_)
      · rw [← coeff_map,hf,coeff_eq_zero_of_natDegree_lt (dA.trans_lt hi),map_zero]
      · rw [← coeff_map,hg,coeff_eq_zero_of_natDegree_lt (dB.trans_lt hi),map_zero]
    have hH : H.Monic := by
      refine monic_of_natDegree_le_of_coeff_eq_one d hd (eq ?_ ?_)
      · rw [← coeff_map,hf,← dA,coeff_natDegree,hA.leadingCoeff,map_one]
      · rw [← coeff_map,hg,← dB,coeff_natDegree,hB.leadingCoeff,map_one]
    exact ⟨H,hH,by rw [← hH.natDegree_map f,hf,dA],hf,hg⟩
  obtain ⟨P,Q,W,hP,dP,hQ,dQ,h₁P,h₁Q⟩ := h₁
  obtain ⟨P',Q',W',hP',dP',hQ',dQ',h₂P,h₂Q⟩ := h₂
  obtain ⟨F,hF,dF,hFp,hFp'⟩ := lift_monic P P' hP dP hP' dP'
  obtain ⟨G,hG,dG,hGq,hGq'⟩ := lift_monic Q Q' hQ dQ hQ' dQ'
  obtain ⟨T,hT,hT'⟩ := lift W W'
  have combine (H : Polynomial (ZMod (a*b))) (h₁ : X^n-1 ∣ H.map f)
      (h₂ : X^n-1 ∣ H.map g) : X^n-1 ∣ H := by
    obtain ⟨U,hU⟩ := h₁
    obtain ⟨V,hV⟩ := h₂
    obtain ⟨D,hD,hD'⟩ := lift U V
    refine ⟨D,?_⟩
    ext i
    apply eq
    · rw [← coeff_map,← coeff_map,hU,Polynomial.map_mul,hD,Polynomial.map_sub,
        Polynomial.map_pow,map_X,Polynomial.map_one]
    · rw [← coeff_map,← coeff_map,hV,Polynomial.map_mul,hD',Polynomial.map_sub,
        Polynomial.map_pow,map_X,Polynomial.map_one]
  refine ⟨F,G,T,hF,dF,hG,dG,combine _ ?_ ?_,combine _ ?_ ?_⟩
  · rwa [Polynomial.map_mul,hFp,hT]
  · rwa [Polynomial.map_mul,hFp',hT']
  · rwa [Polynomial.map_mul,hGq,Polynomial.map_sub,Polynomial.map_one,hT]
  · rwa [Polynomial.map_mul,hGq',Polynomial.map_sub,Polynomial.map_one,hT']

/-- When the period is invertible modulo g, any cover splits the
constant one without changing either degree. -/
theorem split_cover_free (hn : 0 < n) (hg : 2 ≤ g) (hc : Nat.Coprime n g)
    (hw : WindowCover n g L R) : SplitCover n g L R 1 := by
  have local_cover (p : ℕ) (hp : p.Prime) (hd : p ∣ g) : WindowCover n p L R := by
    letI : Fact p.Prime := ⟨hp⟩
    let φ := ZMod.castHom hd (ZMod p)
    obtain ⟨P,Q,hP,dP,hQ,dQ,he⟩ := hw
    refine ⟨_,_,hP.map φ,(hP.natDegree_map φ).trans dP,
      hQ.map φ,(hQ.natDegree_map φ).trans dQ,?_⟩
    simpa only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,map_X,
      Polynomial.map_one] using Polynomial.map_dvd φ he
  clear hw
  induction g using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => omega
  | hp p k hp hk =>
    letI : Fact p.Prime := ⟨hp⟩
    have hd : p ∣ p^k := dvd_pow (dvd_refl _) hk.ne'
    exact residue_prime_power hn hk (hc.of_dvd_right hd) (local_cover p hp hd)
  | h a b ha hb hab iha ihb =>
    exact residue_glue_pair ha hab
      (iha ha (hc.of_dvd_right (dvd_mul_right _ _))
        (fun p hp hd => local_cover p hp (dvd_mul_of_dvd_left hd b)))
      (ihb hb (hc.of_dvd_right (dvd_mul_left _ _))
        (fun p hp hd => local_cover p hp (dvd_mul_of_dvd_right hd a)))

end TongWorld.ArithmeticCuts
