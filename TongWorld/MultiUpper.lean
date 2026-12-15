import TongWorld.RecordUpper
import TongWorld.MixedCoordinates
import TongWorld.CarryGrid
import TongWorld.MultiTransport

/-! # Denominators for abelian addition at any divisor of the order -/

namespace TongWorld.ArithmeticCuts

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {R n m : ℕ}

/-- A construction in order n can be used unchanged in order Rn
when its numerator transforms by a scalar under translation.
The group need not split as a product of these orders. -/
theorem multi_transfer (hR : 0 < R) (hn : Fintype.card I = R*n) (hm : 2 ≤ m)
    (b k : ℕ)
    (h : ∀ (K : Type) [Fintype K] [DecidableEq K] [AddCommGroup K],
      Fintype.card K = n →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ q : ℕ, TranslatedGrid K m (b*q) ε ∧ Nat.Coprime q m ∧
          ((b*q:ℕ):ℝ)*ε^k ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ q : ℕ, MultiFeasible (fun i j : I => i+j) m R (b*q) ε ∧ Nat.Coprime q m ∧
        ((b*q:ℕ):ℝ)*ε^k ≤ C := by
  obtain ⟨l,f,g,hf,hg,e,hcard,hadd⟩ := mixed_coordinates I hR ⟨n,hn⟩
  letI := hf
  letI := hg
  have hK : Fintype.card (∀ j, ZMod (g j)) = n := by
    have hx := Fintype.card_congr e
    rw [Fintype.card_prod,hcard,hn] at hx
    exact Nat.eq_of_mul_eq_mul_left hR hx
  obtain ⟨C,hC,hh⟩ := h _ hK
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨q,hq,hc,hb⟩ := hh ε he hu
  refine ⟨q,?_,hc,hb⟩
  have hgrid := carry_grid f g hm hq
  rw [hcard] at hgrid
  exact multi_reindex e (fun x y => hadd x.1 y.1 x.2 y.2) hgrid

/-- The factor n accounts for the trivial eigenvalue on the high digits. -/
theorem multi_factored_upper (hR : 0 < R) (hn : Fintype.card I = R*n) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ q : ℕ, MultiFeasible (fun i j : I => i+j) m R (n*q) ε ∧ Nat.Coprime q m ∧
        ((n*q:ℕ):ℝ)*ε^(n-1) ≤ C := by
  apply multi_transfer I hR hn hm
  intro K _ _ _ hK
  rw [← hK]
  exact addition_thin_grid K hm

/-- Retaining the trivial eigenvalue costs at most one extra power
and makes the entire denominator coprime to the modulus. -/
theorem multi_unit_upper (hR : 0 < R) (hn : Fintype.card I = R*n) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ q : ℕ, MultiFeasible (fun i j : I => i+j) m R q ε ∧ Nat.Coprime q m ∧
        (q:ℝ)*ε^n ≤ C := by
  have h := multi_transfer I hR hn hm 1 n
  simp only [one_mul] at h
  apply h
  intro K _ _ _ hK
  obtain ⟨w,hw,hw0⟩ := nonsingular_weights K
  obtain ⟨hcard,hzero⟩ := estimate_full w hw0
  obtain ⟨C,hC,hf⟩ := spectral_grid w hw hm 1 0 (by decide) (by simp [hzero])
  rw [hcard,hK] at hf
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨_,hz,⟨q,rfl,hc⟩,hb⟩ := hf ε he hu
  rw [one_mul] at hz hb
  exact ⟨q,hz,hc,hb⟩

end TongWorld.ArithmeticCuts
