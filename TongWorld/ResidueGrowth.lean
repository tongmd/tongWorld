import TongWorld.MultiGrowth

/-! # Denominator exponents in a prescribed residue class -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- Uniform bounds and the logarithmic exponent for denominators
congruent to r modulo M on the addition table of a cycle. -/
def ClassGrowth (n m R M r L : ℕ) [NeZero n] : Prop :=
  let D := multiMinimum (fun i j : ZMod n => i+j) m R M r
  (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    A ≤ (D ε:ℝ)^R * ε^L ∧ (D ε:ℝ)^R * ε^L ≤ B) ∧
  Tendsto (fun ε : ℝ => Real.log (D ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((L:ℝ)/R))

/-- Any family of grids with a compatible gcd gives a uniform upper
bound after rounding the scale and lifting to the chosen progression. -/
theorem class_growth_upper {n m R M r L : ℕ} [NeZero n] (hr : 0 < R) (hM : 0 < M)
    (hu : ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ d : ℕ, d ≤ C*t^L ∧ MultiFeasible (fun i j : ZMod n => i+j) m R d (B/(t:ℝ)^R) ∧
        Nat.gcd d M ∣ r) :
    ∃ U : ℝ, 0 < U ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (multiMinimum (fun i j : ZMod n => i+j) m R M r ε:ℝ)^R * ε^L ≤ U := by
  let D := multiMinimum (fun i j : ZMod n => i+j) m R M r
  obtain ⟨C,B,hB,hup⟩ := hu
  have hC : 0 < C := by
    obtain ⟨d,h,hf,_⟩ := hup 1 le_rfl
    simpa using hf.1.trans_le h
  have hB' : 0 < B := one_pos.trans_le hB
  let U := ((C:ℝ)*M)^R * (2^R * B)^L
  have hp : 0 < U := by unfold U; positivity
  refine ⟨U,hp,fun ε he hε => ?_⟩
  obtain ⟨t,ht,hprec,htop⟩ := multi_growth_parameter hr hB he hε
  obtain ⟨d,hbound,⟨hd,a,b,c,F,G,E,ha,hg,hE⟩,hgcd⟩ := hup t ht
  have hf : MultiFeasible (fun i j : ZMod n => i+j) m R d ε := by
    refine ⟨hd,a,b,c,F,G,E,ha,hg,hE.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hprec 2) (by positivity)
  obtain ⟨v,hv,hmod,hle⟩ := multi_class_lift hM hf hgcd
  have hmin : D ε ≤ v := Nat.sInf_le
    (s := {u | MultiFeasible (fun i j : ZMod n => i+j) m R u ε ∧ u ≡ r [MOD M]}) ⟨hv,hmod⟩
  have hmul : D ε ≤ C*M*t^L := by
    rw [mul_right_comm]
    exact hmin.trans (hle.trans (Nat.mul_le_mul_right _ hbound))
  calc
    _ ≤ ((C:ℝ)*M*(t:ℝ)^L)^R * ε^L :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hmul) R) (by positivity)
    _ = ((C:ℝ)*M)^R * ((t:ℝ)^R * ε)^L := by
      rw [mul_pow,mul_pow ((t:ℝ)^R) ε,← pow_mul,← pow_mul,Nat.mul_comm L R,mul_assoc]
    _ ≤ U := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htop L) (by positivity)

/-- The congruence can be imposed after constructing each feasible grid.
The lift increases the denominator by at most a factor of M. -/
theorem class_growth_bounds {n m R M r L : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hr : 0 < R) (hR : R < n) (hM : 0 < M) (hl : 0 < L)
    (hlo : ∀ {d : ℕ} {ε : ℝ}, 0 < ε → d ≡ r [MOD M] →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε → 1 ≤ (d:ℝ)^R * ((n:ℝ)*ε)^L)
    (hu : ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ d : ℕ, d ≤ C*t^L ∧ MultiFeasible (fun i j : ZMod n => i+j) m R d (B/(t:ℝ)^R) ∧
        Nat.gcd d M ∣ r) :
    ClassGrowth n m R M r L := by
  let D := multiMinimum (fun i j : ZMod n => i+j) m R M r
  obtain ⟨U,hp,hup⟩ := class_growth_upper hr hM hu
  have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnL := one_pos.trans (one_lt_pow₀ hn hl.ne')
  have hb (ε : ℝ) (he : 0 < ε) (hε : ε ≤ 1) :
      1/(n:ℝ)^L ≤ (D ε:ℝ)^R * ε^L ∧ (D ε:ℝ)^R * ε^L ≤ U := by
    constructor
    · have hs := multi_minimum_spec (ZMod n) hr hm hM r he
      rw [div_le_iff₀ hnL]
      exact (hlo he hs.2 hs.1).trans_eq (by unfold D; ring)
    exact hup ε he hε
  refine ⟨⟨_,U,one_div_pos.mpr hnL,hp,hb⟩,?_⟩
  have hlim := denominator_exponent (D := fun ε => D ε ^ R) (k := L)
    (one_div_pos.mpr hnL) hp (fun ε he hε => by
      simpa only [Nat.cast_pow] using hb ε he (by linarith))
  refine (hlim.div_const (R:ℝ)).congr' (Eventually.of_forall fun ε => ?_)
  dsimp only
  rw [Nat.cast_pow,Real.log_pow,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]

end TongWorld.ArithmeticCuts
