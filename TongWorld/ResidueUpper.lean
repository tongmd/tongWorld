import TongWorld.SeedUpper
/-! # Controlling the fixed part of a cyclic denominator -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- A splitting on g and a cover on h suffice. The denominators have
exactly the prescribed gcd with M, even if the auxiliary Bézout
identity introduces factors supported on M. -/
theorem residue_upper {n g h d L R M : ℕ} [NeZero n]
    (hm : 2 ≤ g*h) (hr : 0 < R) (hR : R ≤ L) (hM : 0 < M) (hd : 0 < d)
    (hc : Nat.Coprime (g*d) h) (hhM : Nat.Coprime h M)
    (hs : 1 < g*d → SplitCover n g L R d) (hw : 1 < h → WindowCover n h L R) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ D : ℕ, D ≤ C*t^L ∧ MultiFeasible (fun i j : ZMod n => i+j) (g*h) R D (B/(t:ℝ)^R) ∧
        Nat.gcd D M = Nat.gcd d M := by
  have hg := Nat.pos_of_mul_pos_right (by omega : 0 < g*h)
  have hh := Nat.pos_of_mul_pos_left (by omega : 0 < g*h)
  apply seed_upper hm hr hR hM hd hc hhM _ hw
  obtain ⟨A,B,W,hA,dA,hB,dB,h₁,h₂,_⟩ :=
    residue_match (Nat.mul_pos hg hd) hh hc hs hw
  refine ⟨A,B,hA,dA,hB,dB,fun P Q hp hP hQ => residue_start hp W ?_ ?_⟩
  · rwa [hP]
  · rwa [hQ]

end TongWorld.ArithmeticCuts
