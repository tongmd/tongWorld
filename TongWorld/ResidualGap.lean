import TongWorld.ResidualCount
import TongWorld.ResidualPrune
import TongWorld.ResidualRank
import TongWorld.ResidualSplit

/-! # The doubled energy bound on a single matrix

Removing an index with incident cost at least two preserves the desired
bound. On the remaining support we count two principal blocks. The first
may contain off-diagonal errors and the second contains only diagonal
errors. Neither block can have more indices than the rank of the output.
-/

namespace TongWorld.ArithmeticCuts
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {s R m d : ℕ}

private theorem residual_block_cap (hm : 2 ≤ m) (hd : 0 < d)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ) * G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j)
    {a : ℤ} (hb : ¬ (m:ℤ) ∣ a) (T : Finset I)
    (hk : ∀ i ∈ T, ∃ k : ℤ, k * ((d:ℤ) - F i i) = a * d)
    (hoff : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → F i j ≠ 0 →
      (d:ℤ) ∣ a ∧ F i i = 0 ∧ ∀ l ∈ T, F j l = 0) : T.card ≤ R := by
  let f (i : T) := i.val
  have cap := residual_rank hm hd hb (F.submatrix f f) (G.submatrix f f) (Z.submatrix f f)
    (fun i j => by
      simpa only [Matrix.one_apply,Subtype.val_inj,Matrix.submatrix_apply,f] using h i j) (fun i => hk _ i.property) (by
        intro i j hij hf
        obtain ⟨hdv,hz',hrow⟩ := hoff i i.property j j.property (fun h => hij (Subtype.ext h)) hf
        exact ⟨hdv,hz',fun l => hrow l l.property⟩)
  rw [Fintype.card_coe] at cap
  rw [← cap]
  exact (rank_selection_le Z f f).trans hz

/-- No restriction on the rank fraction or the common factors of d and m. -/
theorem residual_energy_gap (hn : Fintype.card I = s + R) (hm : 2 ≤ m) (hd : 0 < d)
    (h0 : ¬ m ∣ d) (h1 : ¬ (m:ℤ) ∣ (d:ℤ)-1) (h2 : ¬ (m:ℤ) ∣ (d:ℤ)+1)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ) * G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j) :
    2 * (s:ℝ) ≤ ∑ i, ∑ j, (F i j:ℝ)^2 := by
  obtain ⟨S,hcost,hdiag,hoff⟩ := residual_prune F
  obtain ⟨a,b,ha,hb,hda,hsplit⟩ := residual_split
    (fun h => h0 (Int.natCast_dvd_natCast.mp h)) h1 h2
  let p (i : I) := ∃ k : ℤ, k * ((d:ℤ) - F i i) = a * d
  let q (i : I) := (∃ k : ℤ, k * ((d:ℤ) - F i i) = b * d) ∧
    ∀ j ∈ S, i ≠ j → F i j = 0
  have hone (i : I) (hi : i ∈ S) : p i ∨ q i := by
    by_cases hzero : F i i = 0
    · exact Or.inl ⟨a,by rw [hzero,sub_zero]⟩
    rcases hsplit _ ((hdiag i hi).resolve_left hzero) with hp|hq
    · exact Or.inl hp
    · refine Or.inr ⟨hq,fun j hj hij => ?_⟩
      exact Classical.byContradiction fun hne => hzero (hoff i hi j hj hij hne).1
  have htwo (i : I) (hi : i ∈ S) (hrow : ∀ j ∈ S, F i j = 0) : p i ∧ q i :=
    ⟨⟨a,by rw [hrow i hi,sub_zero]⟩,⟨b,by rw [hrow i hi,sub_zero]⟩,
      fun j hj _ => hrow j hj⟩
  have hcount := residual_count F S p q hone htwo
  have hp : (S.filter p).card ≤ R := by
    apply residual_block_cap hm hd F G Z hz h ha
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    intro i hi j hj hij hne
    obtain ⟨hz',hrow⟩ := hoff i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij hne
    exact ⟨hda,hz',fun l hl => hrow l (Finset.mem_filter.mp hl).1⟩
  have hq : (S.filter q).card ≤ R := by
    apply residual_block_cap hm hd F G Z hz h hb
    · exact fun _ hi => (Finset.mem_filter.mp hi).2.1
    intro i hi j hj hij hne
    exact (hne ((Finset.mem_filter.mp hi).2.2 j (Finset.mem_filter.mp hj).1 hij)).elim
  rw [hn,Nat.cast_add] at hcost
  have hcount' : 2 * (S.card : ℝ) ≤ (R:ℝ) + R + ∑ i ∈ S, ∑ j ∈ S, (F i j : ℝ)^2 :=
    hcount.trans (add_le_add (add_le_add (Nat.cast_le.mpr hp) (Nat.cast_le.mpr hq)) le_rfl)
  linarith only [hcost,hcount']

/-- Convert the cleared residual back to the relative error convention. -/
theorem identity_double_energy (hn : Fintype.card I = s + R) (hm : 2 ≤ m) (hd : 0 < d)
    (h0 : ¬ m ∣ d) (h1 : ¬ (m:ℤ) ∣ (d:ℤ)-1) (h2 : ¬ (m:ℤ) ∣ (d:ℤ)+1)
    (B G : Matrix I I ℤ) (Z E : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (ha : ∀ i j, Z i j = (B i j:ℝ) / d)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + E i j = (1 : Matrix I I ℝ) i j) :
    2 * (s:ℝ) ≤ (d:ℝ)^2 * (∑ i, ∑ j, E i j ^ 2) := by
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
  have gap := residual_energy_gap hn hm hd h0 h1 h2 F G Z hz (by
    intro i j
    rw [← grid, mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
    exact h i j)
  simpa only [← grid,mul_pow,← Finset.mul_sum] using gap

end TongWorld.ArithmeticCuts
