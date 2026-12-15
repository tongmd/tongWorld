import TongWorld.WindowFeasible
import TongWorld.WindowHensel
import TongWorld.WindowLift

/-! # A uniform cyclic construction from a modular polynomial cover -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- Once an exact recurrence and its modular complement are fixed, the
variable factor of the denominator can avoid any prescribed modulus
coprime to the auxiliary prime. -/
theorem window_seed_upper {n m L R q d M : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hr : 0 < R) (hR : R ≤ L) (hd : 0 < d) (hq' : q.Prime)
    (hmc : Nat.Coprime m q) (hdc : Nat.Coprime d q) (hc : Nat.Coprime q M)
    (P Q : ℤ[X]) (a : Fin L → ZMod q)
    (hP : P.Monic) (hPL : P.natDegree = L)
    (hi : Irreducible (P.map (Int.castRingHom ℚ)))
    (hQ : Q.Monic) (hQR : Q.natDegree = R) (ha : Function.Injective a)
    (h1 : P.map (Int.castRingHom (ZMod q)) = ∏ i, (X-C (a i)))
    (z : ℕ → ℤ) (hz : oddAct P z = 0)
    (hz' : ∀ k, (↑(m*d:ℕ):ℤ) ∣ oddAct Q ((d:ℤ) • cycleSpike n - z) k) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ D : ℕ, D ≤ C*t^L ∧ MultiFeasible (fun i j : ZMod n => i+j) m R D (B/(t:ℝ)^R) ∧
        Nat.gcd D M = Nat.gcd d M := by
  have hL := hr.trans_le hR
  letI : Fact q.Prime := ⟨hq'⟩
  refine ⟨d*q^L,_,window_cost_pos n L (m*d) z,fun t ht => ?_⟩
  let j := (Nat.log q t).succ
  have ht' : t ≤ q^j := (Nat.lt_pow_succ_log_self hq'.one_lt t).le
  have hb : q^j ≤ q*t := by
    unfold j
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self q (by omega))
  have hj : 0 < j*L := Nat.mul_pos (Nat.succ_pos _) hL
  letI : Fact (1 < q^(j*L)) := ⟨Nat.one_lt_pow hj.ne' hq'.one_lt⟩
  obtain ⟨H,G,hh,hr',hg,hco,he⟩ := window_factor P hP hPL a ha h1 (j*L) hj R hR
  obtain ⟨A,v,hA,haR,hv,hb'⟩ := window_error (Nat.mul_pos (by omega : 0 < m) hd)
    hL (pow_mul q j L) P hP hPL hi z hz H G hh hr' hg hco he
  have hcop := (Nat.coprime_mul_iff_left.mpr ⟨hmc,hdc⟩).pow_right (j*L)
  refine ⟨d*q^(j*L),?_,window_feasible hm hd (pow_pos hq'.pos _) hcop hr hR ht ht'
    (pow_mul q j L) Q A hQ hQR hA haR z v hz' hv hb',
    (hc.pow_left _).gcd_mul_right_cancel _⟩
  rw [pow_mul,Nat.mul_assoc,← mul_pow]
  gcongr

/-- A cover of the period polynomial allows denominators O(t^L) at
tolerance O(t^(-R)). Only the sum of the R terms is put on the grid. -/
theorem window_upper {n m L R : ℕ} [NeZero n] (hm : 2 ≤ m) (hr : 0 < R) (hR : R ≤ L)
    (P₀ Q₀ : Polynomial (ZMod m)) (hp : P₀.Monic) (hpL : P₀.natDegree = L)
    (hq : Q₀.Monic) (hqR : Q₀.natDegree = R) (h : X^n - 1 ∣ P₀*Q₀) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ d : ℕ, d ≤ C*t^L ∧ MultiFeasible (fun i j : ZMod n => i+j) m R d (B/(t:ℝ)^R) := by
  have hL := hr.trans_le hR
  obtain ⟨q,P,Q,a,hq',hmc,hP,hPL,hi,hQ,hQR,hP₀,hQ₀,ha,h1,h2,ha'⟩ :=
    window_lift hm hL P₀ Q₀ hp hpL hq hqR
  letI : Fact q.Prime := ⟨hq'⟩
  obtain ⟨d,U,V,hd,hdc,hu⟩ := window_bezout P Q a hP hPL hQ hQR h1 h2 ha'
  have hPQ : X^n-1 ∣ (P*Q).map (Int.castRingHom (ZMod m)) := by
    rwa [Polynomial.map_mul,hP₀,hQ₀]
  obtain ⟨z,hz,hz'⟩ := window_start P Q U V hP hPQ hu
  obtain ⟨A,B,hB,h⟩ := window_seed_upper hm hr hR hd hq' hmc hdc
    (Nat.coprime_one_right q) P Q a hP hPL hi hQ hQR ha h1 z hz hz'
  refine ⟨A,B,hB,fun t ht => ?_⟩
  obtain ⟨D,hl,hf,_⟩ := h t ht
  exact ⟨D,hl,hf⟩

end TongWorld.ArithmeticCuts
