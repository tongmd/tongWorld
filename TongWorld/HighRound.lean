import TongWorld.WindowUpper

/-! # Rounding a prescribed top coefficient on a coprime grid -/

namespace TongWorld.ArithmeticCuts

open Polynomial

variable {n p M L R : ℕ}

private theorem high_initial (hL : 0 < L) (P : ℤ[X]) (hP : P.Monic)
    (h : P.map (Int.castRingHom (ZMod p)) = X^L) :
    ∃ z : ℕ → ℤ, oddAct P z = 0 ∧
      ∀ k : ℕ, (p:ℤ) ∣ (if k=L-1 then 1 else 0) - z k := by
  let x (k : ℕ) : ℤ := if k=L-1 then 1 else 0
  have hx : oddAct (X^L) x = 0 := by
    funext k
    rw [window_coeff (show (X^L : ℤ[X]).natDegree < L+1 by simp)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_X_pow]
    split_ifs with hi
    · simp [x,show k+i ≠ L-1 by omega]
    · exact zero_mul _
  exact window_exact hP x (window_multiple (by rw [Polynomial.map_pow,map_X,h]) x hx)

private theorem high_estimate {d t u : ℕ} (hR : R ≤ L) (hn : 0 < n)
    (ht : 1 ≤ t) (hu : t ≤ u) (he : d = u^L) (z f : ℕ → ℤ)
    (hb : ∀ k, |f k| ≤ (p:ℤ)*↑(u^(L-R):ℕ)*windowMass L z k)
    (k : ℕ) (hk : k ≤ 3*(n-1)) :
    |(f k:ℝ)| ≤ (d:ℝ)*windowCost n L p z/(t:ℝ)^R := by
  have hm (i) : 0 ≤ (windowMass L z i:ℝ) :=
    Int.cast_nonneg.mpr (window_mass_nonneg _ _ _)
  have hb' : (p:ℝ)*(windowMass L z k:ℝ) ≤ windowCost n L p z := by
    have hsum := Finset.single_le_sum (f := fun i => (windowMass L z i:ℝ))
      (fun i _ => hm i)
      (show k ∈ Finset.range (3*(n-1)+1) from Finset.mem_range.mpr (by omega))
    have hpn : (p:ℝ) ≤ n*(p:ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left p hn
    exact (mul_le_mul hpn hsum (hm k) (by positivity)).trans
      (le_add_of_nonneg_left zero_le_one)
  have he' : (u:ℝ)^(L-R)*t^R ≤ (d:ℝ) := by
    have h : u^(L-R)*t^R ≤ d := by
      calc
        _ ≤ u^(L-R)*u^R := by gcongr
        _ = d := by rw [← pow_add,Nat.sub_add_cancel hR,he]
    exact_mod_cast h
  have hf : |(f k:ℝ)| ≤ (p:ℝ)*u^(L-R)*(windowMass L z k:ℝ) := by
    exact_mod_cast hb k
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (p:ℝ)*u^(L-R)*(windowMass L z k:ℝ)*t^R := by gcongr
    _ = ((u:ℝ)^(L-R)*t^R)*((p:ℝ)*(windowMass L z k:ℝ)) := by ring
    _ ≤ _ := mul_le_mul he' hb' (mul_nonneg (by positivity) (hm k)) (by positivity)

/-- A length-L spike modulo p admits a small integral representative
whose values satisfy an order-R recurrence modulo the varying denominator.
The denominator can avoid any fixed finite set of primes. -/
theorem high_round (hp : p.Prime) (hM : 0 < M) (hr : 0 < R) (hR : R ≤ L) (hl : L < n) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ (d : ℕ) (f : ℕ → ℤ), 0 < d ∧ Nat.Coprime d (p*M) ∧ d ≤ C*t^L ∧
        (∀ i j k : Fin n, |(f (i.val+j.val+k.val) : ℝ)| ≤ (d:ℝ)*B/(t:ℝ)^R) ∧
        (∀ k : ℕ, f k ≡ (if k = L-1 then (d:ℤ) else 0) [ZMOD (p:ℤ)]) ∧
        (∃ c : Fin R → ℤ, ∀ k : ℕ, f (k+R) ≡ ∑ i, c i * f (k+i.val) [ZMOD (d:ℤ)]) := by
  have hL := hr.trans_le hR
  have hK := hp.two_le.trans (Nat.le_mul_of_pos_right p hM)
  letI : Fact (1 < p*M) := ⟨hK⟩
  obtain ⟨q,P,_,a,hq,hc,hP,dP,hi,_,_,hPK,_,ha,h1,_,_⟩ :=
    window_lift hK hL (X^L) (X^R) (monic_X_pow _) (natDegree_X_pow _)
      (monic_X_pow _) (natDegree_X_pow _)
  have hPp : P.map (Int.castRingHom (ZMod p)) = X^L := by
    have hx : P.map (Int.castRingHom (ZMod (p*M))) =
        (X^L : ℤ[X]).map (Int.castRingHom (ZMod (p*M))) := by
      rw [hPK,Polynomial.map_pow,map_X]
    simpa only [Polynomial.map_pow,map_X] using window_restrict (dvd_mul_right p M) hx
  obtain ⟨z,hz,hzp⟩ := high_initial hL P hP hPp
  letI : Fact q.Prime := ⟨hq⟩
  refine ⟨q^L,_,window_cost_pos n L p z,fun t ht => ?_⟩
  let j := (Nat.log q t).succ
  have ht' : t ≤ q^j := (Nat.lt_pow_succ_log_self hq.one_lt t).le
  have hb : q^j ≤ q*t := by
    unfold j
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self q (by omega))
  have hj : 0 < j*L := Nat.mul_pos (Nat.succ_pos _) hL
  let d := q^(j*L)
  letI : Fact (1 < q^(j*L)) := ⟨Nat.one_lt_pow hj.ne' hq.one_lt⟩
  obtain ⟨H,G,hh,hr',hg,hco,he⟩ := window_factor P hP dP a ha h1 (j*L) hj R hR
  obtain ⟨A,v,hA,haR,hv,hb'⟩ := window_error hp.pos hL (pow_mul q j L)
    P hP dP hi z hz H G hh hr' hg hco he
  let f := (d:ℤ) • z - (p:ℤ) • v
  refine ⟨d,f,pow_pos hq.pos _,hc.symm.pow_left _,?_,fun i j' k => ?_,fun k => ?_,?_⟩
  · unfold d
    rw [pow_mul,← mul_pow]
    gcongr
  · exact high_estimate hR (by omega) ht ht' (pow_mul q j L) z f hb'
      (i.val+j'.val+k.val) (by omega)
  · rw [Int.modEq_iff_dvd]
    have heq : (if k=L-1 then (d:ℤ) else 0) - f k =
        (d:ℤ)*((if k=L-1 then 1 else 0) - z k) + (p:ℤ)*v k := by
      simp only [f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      split <;> ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right (hzp k) _) (dvd_mul_right _ _)
  · apply window_recur hA haR
    intro k
    simp only [f,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (hv k) _)

end TongWorld.ArithmeticCuts
