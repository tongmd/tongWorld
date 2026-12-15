import TongWorld.DiagonalExcess
import TongWorld.DiagonalCost
import TongWorld.DoubleEnergy
import TongWorld.ThreeBlocks

/-! # The next two energy levels of simultaneous approximation -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m d : ℕ} (e : I ↪ Entries A) (C D W : V → Prop)
    (hc : Separates e C) (hi : IndependentBlock e C D)
    (hj : IndependentBlock e C W) (hk : IndependentBlock e D W)
    (hn : Fintype.card I = s + R) (hm : 2 ≤ m) (hd : 0 < d)
    (hl : ¬ m ∣ Nat.lcm (d-1) (d+1))

include hn hm hd hl in
/-- Each row with a diagonal error of absolute value at least two
pays at least four units. Removing these rows yields a second bound
on precisely the same count. -/
theorem matrix_block_cost [DecidableEq I]
    (B G : Matrix I I ℤ) (Z E : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (ha : ∀ i j, Z i j = (B i j:ℝ) / d)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + E i j = (1 : Matrix I I ℝ) i j) :
    let H := (d:ℝ)^2 * ∑ i, E i i ^ 2
    let L := (d:ℝ)^2 * ∑ i, ∑ j, E i j ^ 2
    3*(s:ℝ) + 2*H ≤ 3*L ∧ (¬ m ∣ d → 3*(s:ℝ)+H ≤ 2*L ∧ 4*(s:ℝ)+2*H ≤ 3*L) := by
  let F := Matrix.of fun i j => (d:ℤ)*((1 : Matrix I I ℤ) i j - (m:ℤ)*G i j) - B i j
  have grid (i j : I) : (d:ℝ)*E i j = (F i j:ℝ) := by
    have he : E i j = (1 : Matrix I I ℝ) i j - (m:ℝ)*G i j - (B i j:ℝ)/d := by
      rw [← ha]
      linarith only [h i j]
    rw [he]
    simp only [F,Matrix.of_apply,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Matrix.one_apply,
      apply_ite Int.cast,Int.cast_one,Int.cast_zero]
    field_simp
    ring
  have hF : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j := by
    intro i j
    rw [← grid, mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
    exact h i j
  have hcost := diagonal_cost hn hm hd hl F G Z hz hF
  have hcharge := (large_diagonal_charge F).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
  have hnon : (0:ℝ) ≤ (Finset.univ.filter fun i => 2 ≤ |F i i|).card := by positivity
  simp only [← grid,mul_pow,← Finset.mul_sum] at hcost hcharge
  dsimp only
  refine ⟨by linarith only [hcost,hcharge,hnon],fun h0 => ?_⟩
  have h1 : ¬ (m:ℤ) ∣ (d:ℤ)-1 := by
    intro hu
    apply hl
    refine dvd_trans ?_ (Nat.dvd_lcm_left _ _)
    exact Int.natCast_dvd_natCast.mp (by rwa [Nat.cast_sub hd,Nat.cast_one])
  have h2 : ¬ (m:ℤ) ∣ (d:ℤ)+1 := by
    intro hu
    apply hl
    refine dvd_trans ?_ (Nat.dvd_lcm_right _ _)
    exact_mod_cast hu
  have hg := diagonal_excess hn hm hd h0 h1 h2 F G Z hz hF
  simp only [← grid,mul_pow,← Finset.mul_sum] at hg
  constructor <;> linarith only [hcost,hg,hnon]

variable (B G : Entries A → ℤ) (Z E : Entries A → ℝ)
    (hz : (tabulate C Z).rank ≤ R) (hz' : (tabulate D Z).rank ≤ R)
    (hz'' : (tabulate W Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x)

include hn hm hd hl hc hz ha h in
theorem splice_block_cost :
    let H := (d:ℝ)^2 * ∑ i, E (e i) ^ 2
    let L := (d:ℝ)^2 * ∑ i, ∑ j, (spliceMatrix e C E i j)^2
    3*(s:ℝ) + 2*H ≤ 3*L ∧ (¬ m ∣ d → 3*(s:ℝ)+H ≤ 2*L ∧ 4*(s:ℝ)+2*H ≤ 3*L) := by
  have hw := matrix_block_cost hn hm hd hl (spliceMatrix e C B) (spliceMatrix e C G)
    (spliceMatrix e C Z) (spliceMatrix e C E) ((splice_rank e C Z).trans hz)
    (fun i j => ha _) (fun i j => (h _).trans (splice_support e C hc i j))
  simpa only [spliceMatrix,Matrix.of_apply,splice_self] using hw

include hn hm hd hl hc hi hz hz' ha h in
theorem two_cut_third_level (h0 : ¬ m ∣ d) :
    3*(s:ℝ) ≤ (d:ℝ)^2 * ∑ x, E x ^ 2 := by
  have hpair := mul_le_mul_of_nonneg_left (splice_pair_energy e C D hc hi E) (sq_nonneg (d:ℝ))
  have hC := ((splice_block_cost e C hc hn hm hd hl B G Z E hz ha h).2 h0).1
  have hD := ((splice_block_cost e D hi.1 hn hm hd hl B G Z E hz' ha h).2 h0).1
  linarith only [hpair,hC,hD]

include hn hm hd hl hc hi hj hk hz hz' hz'' ha h in
theorem three_cut_gap :
    3*(s:ℝ) ≤ (d:ℝ)^2 * ∑ x, E x ^ 2 ∧
    (¬ m ∣ d → 4*(s:ℝ) ≤ (d:ℝ)^2 * ∑ x, E x ^ 2) := by
  have ht := mul_le_mul_of_nonneg_left (splice_triple_energy e C D W hc hi hj hk E)
    (sq_nonneg (d:ℝ))
  have hC := splice_block_cost e C hc hn hm hd hl B G Z E hz ha h
  have hD := splice_block_cost e D hi.1 hn hm hd hl B G Z E hz' ha h
  have hW := splice_block_cost e W hj.1 hn hm hd hl B G Z E hz'' ha h
  refine ⟨by linarith only [ht,hC.1,hD.1,hW.1],fun h0 => ?_⟩
  linarith only [ht,(hC.2 h0).2,(hD.2 h0).2,(hW.2 h0).2]

end TongWorld.ArithmeticCuts
end
