import TongWorld.OddExponent
import TongWorld.FiveRecords

/-! # Recovery of quadratic splitting from a denominator exponent -/

namespace TongWorld.ArithmeticCuts
open Filter Topology Polynomial

def TwoLimit (M : ℝ → ℕ) (x : ℝ) : Prop :=
  Tendsto (fun ε : ℝ => Real.log (M ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 x)

def OddSplit (r m : ℕ) : Prop :=
  ∃ a : Fin r → ZMod m, (X^(2*r+1)-1 : Polynomial (ZMod m)) =
    (X-1) * ∏ i, (X^2 - C (a i)*X + 1)

variable {r m : ℕ}

/-- On a cycle of order N = p^k ≥ 5 with p odd, the correction modulus p gives the smaller exponent.
All reciprocal quadratic factors then coincide modulo p. -/
theorem odd_power_exponent {p k : ℕ} (hp : p.Prime) (hn : 2*r+1 = p^k)
    (hr : 2 ≤ r) : CycleGrowth (2*r+1) p 2 (2*r-1) 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show 2*(l+2)-1=2*l+3 by omega]
  refine odd_split_exponent hp.two_le (fun _ => 2) ?_
  have h : (X^2-C 2*X+1 : Polynomial (ZMod p)) = (X-1)^2 := by
    rw [_root_.map_ofNat]
    ring
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,h,← pow_mul,← pow_succ',
    hn,sub_pow_char_pow,one_pow]

private theorem odd_split_limit (hr : 2 ≤ r) (hm : 2 ≤ m) (hs : OddSplit r m) :
    TwoLimit (multiMinimum (fun i j : ZMod (2*r+1) => i+j) m 2 1 0) ((2*(r:ℝ)-1)/2) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨a,ha⟩ := hs
  have he : ((↑(2*l+3:ℕ):ℝ)/(2:ℕ)) = (2*↑(l+2:ℕ)-1)/2 := by push_cast; ring
  rw [← he]
  exact (odd_split_exponent hm a ha).2

/-- An exponent at one rank distinguishes the two arithmetic cases.
It also determines whether the entire period splits into reciprocal pairs. -/
theorem prime_two_iff (hn : (2*r+1).Prime) (hr : 2 ≤ r) (hm : 2 ≤ m) :
    let M := multiMinimum (fun i j : ZMod (2*r+1) => i+j) m 2 1 0
    (primeObstruction (2*r+1) m 2 ↔ TwoLimit M r) ∧
    (¬primeObstruction (2*r+1) m 2 ↔ TwoLimit M ((2*(r:ℝ)-1)/2)) ∧
    (OddSplit r m ↔ TwoLimit M ((2*(r:ℝ)-1)/2)) := by
  intro M
  have hL (h : primeObstruction (2*r+1) m 2) : TwoLimit M r := by
    simpa [M,TwoLimit] using ((prime_two_exponent hn hr hm).1 h).2
  have hS (h : ¬primeObstruction (2*r+1) m 2) : OddSplit r m :=
    odd_factors_of_no_obstruction hn hm h
  have hlow (h : ¬primeObstruction (2*r+1) m 2) := odd_split_limit hr hm (hS h)
  have hne (h : TwoLimit M r) (h' : TwoLimit M ((2*(r:ℝ)-1)/2)) : False := by
    have := tendsto_nhds_unique h h'
    linarith only [this]
  exact ⟨⟨hL, fun h => Classical.byContradiction fun ho => hne h (hlow ho)⟩,
    ⟨hlow,fun h ho => hne (hL ho) h⟩,
    ⟨odd_split_limit hr hm,fun h => hS fun ho => hne (hL ho) h⟩⟩

/-- An arbitrary transitive exact merge of prime cardinality at least five
has the same two-product classification, even if the action has a kernel. -/
theorem record_prime_two {I : Type*} [Fintype I] [DecidableEq I]
    {H : Type*} [Group H] [MulAction H I] (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = 2*r+1) (hn : (2*r+1).Prime) (hr : 2 ≤ r) (hm : 2 ≤ m) :
    let M := multiMinimum D m 2 1 0
    (primeObstruction (2*r+1) m 2 ↔ TwoLimit M r) ∧
    (¬primeObstruction (2*r+1) m 2 ↔ TwoLimit M ((2*(r:ℝ)-1)/2)) ∧
    (OddSplit r m ↔ TwoLimit M ((2*(r:ℝ)-1)/2)) := by
  letI := RecordMerge.recordGroup o D ht hD
  letI : Fact (2*r+1).Prime := ⟨hn⟩
  let e : I ≃+ ZMod (2*r+1) := addEquivOfPrimeCardEq (p := 2*r+1)
    (by rw [Nat.card_eq_fintype_card,hI]) (by rw [Nat.card_eq_fintype_card,ZMod.card])
  have hM : multiMinimum D m 2 1 0 =
      multiMinimum (fun i j : ZMod (2*r+1) => i+j) m 2 1 0 :=
    funext fun ε => multi_equiv_minimum e m 2 1 0 ε
  rw [hM]
  exact prime_two_iff hn hr hm

end TongWorld.ArithmeticCuts
