import TongWorld.RecordLift
import TongWorld.RecordCongruence
import TongWorld.SpectralError

/-! # Constructing one product for an arbitrary finite abelian group -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

private theorem precision_step {C ε : ℝ} {L : ℕ} (hl : 0 < L) (hc : 1 ≤ C)
    (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ t : ℕ, 0 < t ∧ L ∣ t ∧ C ≤ (t:ℝ) ∧ C/t ≤ ε ∧ (t:ℝ)*ε ≤ L*(C+1) := by
  let k := ⌈C/ε⌉₊
  have hc0 : 0 < C := by linarith
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hle : C/ε ≤ (L*k:ℕ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left k hl))
  have hlo := (div_le_iff₀ he).mp hle
  have hhi := mul_lt_mul_of_pos_right (show (k:ℝ) < C/ε+1 from
    Nat.ceil_lt_add_one (by positivity)) he
  rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at hhi
  refine ⟨L*k,Nat.mul_pos hl hk,dvd_mul_right _ _,hlo.trans
    (mul_le_of_le_one_right (by positivity) hu),?_,?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hhi.le.trans (add_le_add_left hu _)) (by positivity)

/-- At a fixed record count and modulus this is the exponent of the
reciprocal error. The larger exponent occurs only for the restricted
minimum when the count and the modulus have a common prime. -/
def recordExponent (N m : ℕ) (restrict : Bool) : ℕ :=
  if restrict = true → Nat.Coprime N m then N-1 else N

variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

/-- The number of nonzero eigenvalues controls the denominator. -/
theorem spectral_grid [AddCommGroup I] (w : I → ℤ) (hw : Function.Injective (recordEigen w))
    (hm : 2 ≤ m) (b : ℕ) (z : ℤ) (hb : 0 < b)
    (hz : ∀ i : I, (∑ χ ∈ (activeCharacters w)ᶜ, χ i) =
      (Fintype.card I:ℂ)*((z:ℂ)/b)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, TranslatedGrid I m d ε ∧
        (∃ q : ℕ, d = b*q ∧ Nat.Coprime q m) ∧
        (d:ℝ)*ε^(activeCharacters w).card ≤ K := by
  have hm' : 2 ≤ m*b := hm.trans (Nat.le_mul_of_pos_right _ hb)
  obtain ⟨L,hL,hcon⟩ := record_congruence w hw (m*b) hm'
  obtain ⟨C,hC,hest⟩ := spectral_error w b z hb hz
  let n := (activeCharacters w).card
  have hc0 : 0 < C := by linarith
  refine ⟨b*(C*(L*(C+1)))^n,by positivity,fun ε he hu => ?_⟩
  obtain ⟨t,ht,hdiv,htC,he',htu⟩ := precision_step hL hC he hu
  let D := (recordSystem w t).det
  obtain ⟨hd,hcop,hr,q,hq⟩ := hcon t ht hdiv
  obtain ⟨hbnd,herr⟩ := hest t htC hd
  rw [Nat.cast_mul] at hcop
  simp only [Nat.cast_mul] at hr
  refine ⟨b*D.natAbs,translated_grid hcop hb hd z _ q hr hq
    (fun i => (herr i).trans he'),⟨D.natAbs,rfl,?_⟩,?_⟩
  · have h' : IsCoprime (m:ℤ) D :=
      hcop.of_isCoprime_of_dvd_left (dvd_mul_right _ _)
    simpa using (Int.isCoprime_iff_nat_coprime.mp h').symm
  rw [Nat.cast_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hbnd (by positivity : 0 ≤ ε^n)).trans ?_
  rw [← mul_pow,mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htu hc0.le) n

theorem spectral_product [AddCommGroup I] (w : I → ℤ) (hw : Function.Injective (recordEigen w))
    (hm : 2 ≤ m) (b : ℕ) (z : ℤ) (hb : 0 < b)
    (hz : ∀ i : I, (∑ χ ∈ (activeCharacters w)ᶜ, χ i) =
      (Fintype.card I:ℂ)*((z:ℂ)/b)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible (fun i j : I => i+j) m d ε ∧
        (∃ q : ℕ, d = b*q ∧ Nat.Coprime q m) ∧
        (d:ℝ)*ε^(activeCharacters w).card ≤ K := by
  obtain ⟨K,hK,h⟩ := spectral_grid w hw hm b z hb hz
  refine ⟨K,hK,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hq,hbnd⟩ := h ε he hu
  exact ⟨d,hf.feasible,hq,hbnd⟩

/-- Removing the trivial eigenvalue only charges the group order.
The remaining denominator factor avoids every prime of the modulus. -/
theorem addition_thin_grid (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ q : ℕ, TranslatedGrid I m (Fintype.card I*q) ε ∧
        Nat.Coprime q m ∧ ((Fintype.card I*q:ℕ):ℝ)*ε^(Fintype.card I-1) ≤ C := by
  obtain ⟨w,hw,hw0⟩ := separating_weights I 0
  rw [Int.cast_zero] at hw0
  obtain ⟨hcard,hzero⟩ := estimate_zero w hw hw0
  have hn : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨C,hC,h⟩ := spectral_grid w hw hm _ 1 hn (by
    intro i
    rw [hzero,Int.cast_one,mul_one_div,div_self (by exact_mod_cast hn.ne')])
  rw [hcard] at h
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨_,hf,⟨q,rfl,hc⟩,hb⟩ := h ε he hu
  exact ⟨q,hf,hc,hb⟩

theorem addition_thin_upper (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ q : ℕ, MergeFeasible (fun i j : I => i+j) m (Fintype.card I*q) ε ∧
        Nat.Coprime q m ∧ ((Fintype.card I*q:ℕ):ℝ)*ε^(Fintype.card I-1) ≤ C := by
  obtain ⟨K,hK,h⟩ := addition_thin_grid I hm
  refine ⟨K,hK,fun ε he hu => ?_⟩
  obtain ⟨q,hf,hc,hbnd⟩ := h ε he hu
  exact ⟨q,hf.feasible,hc,hbnd⟩

theorem addition_upper (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    (hm : 2 ≤ m) (r : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible (fun i j : I => i+j) m d ε ∧
        (r = true → Nat.Coprime d m) ∧ (d:ℝ)*ε^recordExponent (Fintype.card I) m r ≤ C := by
  unfold recordExponent
  split
  next hcop =>
    obtain ⟨C,hC,h⟩ := addition_thin_upper I hm
    refine ⟨C,hC,fun ε he hu => ?_⟩
    obtain ⟨q,hf,hc,hb⟩ := h ε he hu
    exact ⟨_,hf,fun h' => Nat.coprime_mul_iff_left.mpr ⟨hcop h',hc⟩,hb⟩
  next =>
    obtain ⟨w,hw,hw0⟩ := nonsingular_weights I
    obtain ⟨hcard,hzero⟩ := estimate_full w hw0
    obtain ⟨C,hC,h⟩ := spectral_product w hw hm 1 0 (by decide) (by simp [hzero])
    rw [hcard] at h
    refine ⟨C,hC,fun ε he hu => ?_⟩
    obtain ⟨_,hf,⟨q,rfl,hc⟩,hb⟩ := h ε he hu
    rw [one_mul] at hf hb
    exact ⟨q,hf,fun _ => hc,hb⟩

end TongWorld.ArithmeticCuts
