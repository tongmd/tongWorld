import TongWorld.IntegralOuter
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp

/-!
# Counting recoverable tables with a denominator budget

An integral numerator of a real outer product has three integral factors.
For denominator d and modulus m one may reduce each factor modulo md.
A physical error strictly below half a unit in each entry leaves at most
one target over the alphabet 0,...,m-1 per code. The integral correction
is uncharged and can have arbitrary size and rank.
-/

namespace TongWorld.ArithmeticCuts
open scoped Classical
noncomputable section

variable {N m d D : ℕ}

abbrev ResidueTable (N m : ℕ) := Fin N → Fin N → Fin N → Fin m

/-- Only the output of the product has to lie on the grid. -/
def FitsGrid (T : ResidueTable N m) (d : ℕ) : Prop :=
  0 < d ∧ ∃ (a b c : Fin N → ℝ) (A G : Fin N → Fin N → Fin N → ℤ),
    ∀ i j k, a i * b j * c k = (A i j k : ℝ) / d ∧
      |((T i j k).val : ℝ) - (a i * b j * c k + (m:ℝ) * G i j k)| < 1/2

def FitsBudget (T : ResidueTable N m) (D : ℕ) : Prop :=
  ∃ d ≤ D, FitsGrid T d

/-- Equality of numerator residues determines the rounded target,
even if the two corrections differ. -/
theorem round_residue_unique (hd : 0 < d) {x y : Fin m} {a b g h : ℤ}
    (ha : |(x.val:ℝ) - ((a:ℝ)/d + (m:ℝ)*g)| < 1/2)
    (hb : |(y.val:ℝ) - ((b:ℝ)/d + (m:ℝ)*h)| < 1/2)
    (he : a ≡ b [ZMOD (d:ℤ)*m]) : x = y := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp he
  have hc' : (b:ℝ) - a = (d:ℝ)*m*c := by exact_mod_cast hc
  have hdiv : (b:ℝ)/d - (a:ℝ)/d = (m:ℝ)*c := by
    rw [← sub_div, hc']
    field_simp
    ring
  let q := c+h-g
  have hsmall : |((y.val:ℤ) - x.val - (m:ℤ)*q : ℤ)| < 1 := by
    have hh : |(y.val:ℝ) - x.val - (m:ℝ)*((c:ℝ)+h-g)| < 1 := by
      obtain ⟨hl,hu⟩ := abs_lt.mp ha
      obtain ⟨hl',hu'⟩ := abs_lt.mp hb
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp [q]
    exact_mod_cast hh
  obtain ⟨hl,hu⟩ := abs_lt.mp hsmall
  apply Fin.ext
  apply Nat.ModEq.eq_of_lt_of_lt _ x.isLt y.isLt
  exact Nat.modEq_iff_dvd.mpr ⟨q,by omega⟩

private def digitCode (hm : 0 < m) (hd : 0 < d) (hD : d ≤ D) (a : ℤ) : Fin (D*m) :=
  ⟨(a % ((d:ℤ)*m)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by positivity : (d:ℤ)*m ≠ 0))).mpr
      ((Int.emod_lt_of_pos _ (by positivity : 0 < (d:ℤ)*m)).trans_le
        (by exact_mod_cast Nat.mul_le_mul_right m hD))⟩

private theorem digitCode_sound (hm : 0 < m) (hd : 0 < d) (hD : d ≤ D) {a b : ℤ}
    (he : digitCode hm hd hD a = digitCode hm hd hD b) :
    a ≡ b [ZMOD (d:ℤ)*m] := by
  have h := congrArg (fun i : Fin (D*m) => (i.val:ℤ)) he
  simpa only [digitCode, Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by positivity : (d:ℤ)*m ≠ 0))] using h

private theorem grid_integer_form (T : ResidueTable N m) (h : FitsBudget T D) :
    ∃ (d : ℕ) (_ : 0 < d) (_ : d ≤ D) (u v w : Fin N → ℤ)
      (G : Fin N → Fin N → Fin N → ℤ), ∀ i j k,
        |((T i j k).val:ℝ) - (((u i * v j * w k : ℤ) : ℝ) / d + (m:ℝ)*G i j k)| < 1/2 := by
  obtain ⟨d,hD,hd,a,b,c,A,G,h⟩ := h
  have hc (i j k) : (A i j k:ℝ) = ((d:ℝ)*a i) * b j * c k := by
    rw [mul_assoc (d:ℝ), mul_assoc (d:ℝ), (h i j k).1, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨u,v,w,hw⟩ := integral_outer A _ b c hc
  refine ⟨d,hd,hD,u,v,w,G,fun i j k => ?_⟩
  rw [← hw, ← (h i j k).1]
  exact (h i j k).2

/-- Count all tables that admit some denominator at most D, allowing
different denominators and arbitrarily large corrections on each table. -/
theorem residue_capacity (N D : ℕ) (hm : 0 < m) :
    Fintype.card {T : ResidueTable N m // FitsBudget T D} ≤ D * (D*m)^(3*N) := by
  let S := {T : ResidueTable N m // FitsBudget T D}
  choose d hd hD u v w G he using fun T : S => grid_integer_form T.val T.property
  let F := Fin N → Fin (D*m)
  let code (T : S) : Fin D × F × F × F :=
    (⟨d T - 1, by have := hd T; have := hD T; omega⟩,
      fun i => digitCode hm (hd T) (hD T) (u T i),
      fun j => digitCode hm (hd T) (hD T) (v T j),
      fun k => digitCode hm (hd T) (hD T) (w T k))
  have hi : Function.Injective code := by
    intro T U heq
    have deq : d T = d U := by
      have h : d T - 1 = d U - 1 := congrArg (fun p => p.1.val) heq
      have := hd T
      have := hd U
      omega
    have hmod (a b : ℤ)
        (h : digitCode hm (hd T) (hD T) a = digitCode hm (hd U) (hD U) b) :
        a ≡ b [ZMOD (d T:ℤ)*m] := by
      apply digitCode_sound hm (hd T) (hD T)
      simpa only [digitCode, Fin.ext_iff, deq] using h
    apply Subtype.ext
    funext i j k
    apply round_residue_unique (hd T) (he T i j k)
      (by rw [deq]; exact he U i j k)
    exact ((hmod (u T i) (u U i) (congrArg (fun p => p.2.1 i) heq)).mul
      (hmod (v T j) (v U j) (congrArg (fun p => p.2.2.1 j) heq))).mul
      (hmod (w T k) (w U k) (congrArg (fun p => p.2.2.2 k) heq))
  apply (Fintype.card_le_of_injective code hi).trans
  simp only [F,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    show 3*N = N+(N+N) by omega, pow_add]
  exact le_rfl

theorem residue_table_card (N m : ℕ) : Fintype.card (ResidueTable N m) = m^(N^3) := by
  simp only [ResidueTable,Fintype.card_fun,Fintype.card_fin, ← pow_mul]
  ring

end
end TongWorld.ArithmeticCuts
