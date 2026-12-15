import TongWorld.DeformedEquation
import TongWorld.DeformedWeights
import TongWorld.DeformedDet
import TongWorld.DeformedCongruence
import TongWorld.DeformedScale
import TongWorld.DeformedError
import TongWorld.DeformedLift
import TongWorld.TorsionTable

/-! # One product with prescribed common divisors for every finite abelian group -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I] {m L : ℕ}

/-- The total left weight contributes precisely the torsion size
times a unit modulo L. The determinant contributes only a unit. -/
theorem torsion_factored_upper (hm : 2 ≤ m) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ q : ℕ, MergeFeasible (fun i j : I => i+j) m (torsionSize I m*q) ε ∧ Nat.Coprime q L ∧
        ((torsionSize I m*q:ℕ):ℝ)*ε^(Fintype.card I-1) ≤ C := by
  obtain ⟨P,hp,hP,hA⟩ := deformed_weights I hm hL
  obtain ⟨b,q,hb,hq,hqL,R,l,z,hz,hl,hcomm,ho,hf,hmod⟩ := torsion_table I hm hL hP hp
  obtain ⟨A,hR,hzero,hleft,c,hc,horbit⟩ := hA R hcomm ho
    (deformed_reduce I (dvd_mul_left P m) R hmod)
  obtain ⟨L',hL',hstep⟩ := deformation_progression hm hb hL hc
  obtain ⟨C,hC,hdet⟩ := deformed_det A hzero
  let e : I → ℤ := Pi.single z 1
  let f (j k : I) := R j *ᵥ (R k *ᵥ e)
  obtain ⟨K,hK,herr⟩ := deformed_error A hzero c hc horbit l b hb hl f
  have hN : 0 < Fintype.card I := Fintype.card_pos
  let B := (L':ℝ)*((Fintype.card I:ℝ)*K+1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(b:ℝ)*(C*B^(Fintype.card I-1)),by positivity,fun ε he hu => ?_⟩
  obtain ⟨t,ht,hd,htK,hε,htub⟩ := deformation_scale hK hN hL' he hu
  let D := (1 + (t:ℤ) • A).det
  obtain ⟨hdiv,r,hr,heq⟩ := deformed_equation A R z l hz (hleft l hf) hR hf t
  obtain ⟨hD,hmt,hcd,htd,hcop,hDL⟩ := hstep t D hd hdiv
  obtain ⟨hV,a,s,hprod⟩ := deformed_congruence A R z hR
    (deformed_reduce I (dvd_mul_right m P) R hmod) c horbit t D hmt hcd htd r hr
  refine ⟨q*D.natAbs,?_,Nat.coprime_mul_iff_left.mpr ⟨hqL,hDL⟩,?_⟩
  · rw [← mul_assoc,← hq]
    apply deformed_lift_feasible hcop hb hD r a s
      (fun i j k => (R j *ᵥ (R (z-k) *ᵥ r)) i) hV hprod
    intro i j k
    have hx := heq j (z-k)
    exact deformation_fraction hD ht hb he hε (herr j (z-k) _ D t htK hx.1 hx.2 i)
  · rw [← mul_assoc,← hq,Nat.cast_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := mul_le_mul_of_nonneg_right (hdet t ht)
      (pow_nonneg he.le (Fintype.card I-1))
    rw [mul_assoc,← mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htub _) hC.le)

/-- The constructed family has gcd with L equal to that of the torsion size. -/
theorem torsion_class_witness (hm : 2 ≤ m) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible (fun i j : I => i+j) m d ε ∧
        Nat.gcd d L = Nat.gcd (torsionSize I m) L ∧ (d:ℝ)*ε^(Fintype.card I-1) ≤ C := by
  obtain ⟨C,hC,h⟩ := torsion_factored_upper I hm hL
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨q,hf,hcop,hb⟩ := h ε he hu
  exact ⟨_,hf,hcop.gcd_mul_right_cancel _,hb⟩

end TongWorld.ArithmeticCuts
