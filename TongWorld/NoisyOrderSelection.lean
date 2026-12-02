import TongWorld.GeneralGraphSelection
import TongWorld.TemporalSelectionExperiments
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset

/-! Binomial likelihoods from the product of the observed Bernoulli outcomes. -/
namespace TongWorld.TemporalSelection
open scoped BigOperators
open Filter

def bernoulliFailureMass (p : ℝ) (failure : Bool) : ℝ :=
  if failure then 1 - p else p

def failureCount {N : ℕ} (x : Fin N → Bool) : ℝ :=
  ∑ i, if x i then 1 else 0

/-- The pushforward of the independent Bernoulli law by failure count is
binomial with parameters N and 1-p. The real threshold implements floor(ηN). -/
noncomputable def noisyLikelihood (p η : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ x : Fin N → Bool, if failureCount x ≤ η * N
    then productMass (fun _ => bernoulliFailureMass p) x else 0

private def failureSetEquiv (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun S i := decide (i ∈ S)
  left_inv x := by
    funext i
    cases h : x i <;> simp [h]
  right_inv S := by ext i; simp

/-- Group the Bernoulli outcomes by their failure count to obtain the
ordinary binomial probability mass function summed at the threshold. -/
theorem noisyLikelihood_eq_binomial_sum (p η : ℝ) (N : ℕ) :
    noisyLikelihood p η N =
      ∑ k ∈ Finset.range (N + 1), if (k : ℝ) ≤ η * N
        then (N.choose k : ℝ) * ((1 - p) ^ k * p ^ (N - k)) else 0 := by
  classical
  let term (k : ℕ) := if (k : ℝ) ≤ η * N then (1 - p) ^ k * p ^ (N - k) else 0
  have hgroup : noisyLikelihood p η N = ∑ S : Finset (Fin N), term S.card := by
    unfold noisyLikelihood
    apply Fintype.sum_equiv (failureSetEquiv N)
    intro x
    let S := (failureSetEquiv N) x
    have hc : failureCount x = S.card := by
      unfold failureCount
      change _ = ((Finset.univ.filter (fun i => x i = true)).card : ℝ)
      rw [Finset.card_filter]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hp : productMass (fun _ => bernoulliFailureMass p) x =
        (1 - p) ^ S.card * p ^ (N - S.card) := by
      unfold productMass
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => x i = true)]
      have hcard := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset (Fin N))) (fun i => x i = true)
      have hcard' : (Finset.univ.filter (fun i => ¬ x i = true)).card = N - S.card := by
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        change S.card + _ = N at hcard
        omega
      have ht : (∏ i ∈ S, bernoulliFailureMass p (x i)) = (1 - p) ^ S.card := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro i hi
        have hxi : x i = true := by simpa [S, failureSetEquiv] using hi
        simp [hxi, bernoulliFailureMass]
      have hf : (∏ i ∈ Finset.univ.filter (fun i => ¬ x i = true),
          bernoulliFailureMass p (x i)) = p ^ (N - S.card) := by
        rw [← hcard', ← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro i hi
        have hxi : x i = false := Bool.eq_false_of_not_eq_true (Finset.mem_filter.mp hi).2
        simp [hxi, bernoulliFailureMass]
      exact congrArg₂ (· * ·) ht hf
    rw [hc, hp]
  rw [hgroup, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin N)))) (t := Finset.range (N + 1))
    (g := Finset.card) (fun S _ => by
      simp only [Finset.mem_range]
      exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)) (fun S => term S.card)]
  apply Finset.sum_congr rfl
  intro k _
  have hf : (Finset.univ.filter (fun S : Finset (Fin N) => S.card = k)) =
      (Finset.univ : Finset (Fin N)).powersetCard k := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hf, Finset.sum_congr rfl (g := fun _ => term k)
    (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hk : (k : ℝ) ≤ η * N <;> simp [term, hk]

/-- Recording only success or failure pushes the joint episode law forward
to independent Bernoulli coordinates, even when many trials give one outcome. -/
theorem noisyLikelihood_of_independent_trials {A : Type*} [Fintype A]
    (mass : A → ℝ) (success : A → Prop) [DecidablePred success]
    (hsum : ∑ a, mass a = 1) (η : ℝ) (N : ℕ) :
    (∑ x : Fin N → A, if failureCount (fun i => ! decide (success (x i))) ≤ η * N
      then productMass (fun _ => mass) x else 0) =
      noisyLikelihood (successMass mass success) η N := by
  classical
  let fail : A → Bool := fun a => ! decide (success a)
  let readout : (Fin N → A) → Fin N → Bool := fun x i => fail (x i)
  let weight : (Fin N → A) → ℝ := fun x =>
    if failureCount (readout x) ≤ η * N then productMass (fun _ => mass) x else 0
  change (∑ x, weight x) = _
  rw [← Finset.sum_fiberwise Finset.univ readout weight]
  unfold noisyLikelihood
  apply Finset.sum_congr rfl
  intro y _
  have hsingle (b : Bool) :
      (∑ a : A, if fail a = b then mass a else 0) =
        bernoulliFailureMass (successMass mass success) b := by
    cases b
    · unfold bernoulliFailureMass successMass
      simp only [Bool.false_eq_true, if_false]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : success a <;> simp [fail, ha]
    · unfold bernoulliFailureMass successMass
      simp only [if_true]
      rw [← hsum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : success a <;> simp [fail, ha]
  rw [Finset.sum_filter]
  by_cases hy : failureCount y ≤ η * N
  · rw [if_pos hy]
    have hf (x : Fin N → A) :
        (if readout x = y then weight x else 0) =
          ∏ i, if fail (x i) = y i then mass (x i) else 0 := by
      by_cases hx : readout x = y
      · simp [weight, hx, hy, productMass, show ∀ i, fail (x i) = y i from
          fun i => congrFun hx i]
      · rw [if_neg hx]
        obtain ⟨i, hi⟩ : ∃ i, fail (x i) ≠ y i := by
          by_contra! h
          exact hx (funext h)
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    simp_rw [hf]
    rw [← Fintype.prod_sum (fun i a => if fail a = y i then mass a else 0)]
    simp [hsingle, productMass]
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : readout x = y <;> simp [weight, hx, hy]

theorem noisyLikelihood_of_joint_trials {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (edge : V → V → Prop) (q : Fin (Fintype.card V + 1) → ℝ)
    (hsum : ∑ b, q b = 1) (η : ℝ) (N : ℕ) :
    (∑ x : Fin N → JointTrial V,
      if failureCount (fun i => ! decide (jointSuccess edge (x i))) ≤ η * N
      then jointSequenceMass q N x else 0) = noisyLikelihood (operationalSuccess edge q) η N := by
  simpa only [jointSequenceMass, jointSuccess_mass_eq_operationalSuccess] using
    noisyLikelihood_of_independent_trials (jointMass q) (jointSuccess edge)
      (jointMass_sum q hsum) η N

theorem noisyLikelihood_nonneg {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    0 ≤ noisyLikelihood p η N := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · apply productMass_nonneg
    intro _ b
    cases b <;> simp [bernoulliFailureMass, hp, sub_nonneg.mpr hp1]
  · exact le_rfl

theorem noisyLikelihood_perfect {η : ℝ} (hη : 0 ≤ η) (N : ℕ) :
    noisyLikelihood 1 η N = 1 := by
  classical
  let z : Fin N → Bool := fun _ => false
  unfold noisyLikelihood
  rw [Finset.sum_eq_single z]
  · have hz : failureCount z ≤ η * N := by
      simpa [failureCount, z] using mul_nonneg hη (Nat.cast_nonneg N)
    simp [hz, productMass, bernoulliFailureMass, z]
  · intro x _ hx
    have hw : ∃ i, x i = true := by
      by_contra h
      push_neg at h
      exact hx (funext fun i => Bool.eq_false_of_not_eq_true (h i))
    obtain ⟨i, hi⟩ := hw
    have hzero : productMass (fun _ => bernoulliFailureMass 1) x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bernoulliFailureMass, hi])
    simp [hzero]
  · simp

private theorem bernoulli_tilt_sum (p t : ℝ) (N : ℕ) :
    (∑ x : Fin N → Bool, productMass (fun _ => bernoulliFailureMass p) x *
      Real.exp (-t * failureCount x)) = (p + (1 - p) * Real.exp (-t)) ^ N := by
  have hf (x : Fin N → Bool) :
      productMass (fun _ => bernoulliFailureMass p) x * Real.exp (-t * failureCount x) =
        ∏ i, bernoulliFailureMass p (x i) * Real.exp (-t * (if x i then 1 else 0)) := by
    rw [failureCount, Finset.mul_sum, Real.exp_sum, productMass, Finset.prod_mul_distrib]
  simp_rw [hf]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) =>
    bernoulliFailureMass p b * Real.exp (-t * (if b then 1 else 0)))]
  simp [Fintype.sum_bool, bernoulliFailureMass, add_comm]

/-- Exponential tilting of the lower failure tail (upper success tail). -/
theorem noisyLikelihood_chernoff {p η t : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) (N : ℕ) :
    noisyLikelihood p η N ≤
      Real.exp (t * (η * N)) * (p + (1 - p) * Real.exp (-t)) ^ N := by
  classical
  rw [← bernoulli_tilt_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let mass := productMass (fun _ => bernoulliFailureMass p) x
  have hm : 0 ≤ mass := by
    apply productMass_nonneg
    intro _ b
    cases b <;> simp [bernoulliFailureMass, hp, sub_nonneg.mpr hp1]
  change (if failureCount x ≤ η * N then mass else 0) ≤
    Real.exp (t * (η * N)) * (mass * Real.exp (-t * failureCount x))
  rw [mul_left_comm, ← Real.exp_add]
  split_ifs with hx
  · conv_lhs => rw [← mul_one mass]
    exact mul_le_mul_of_nonneg_left
      (Real.one_le_exp_iff.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hx)])) hm
  · exact mul_nonneg hm (Real.exp_pos _).le

/-- A uniform explicit Chernoff exponent, including η=0 and p=0. -/
theorem noisyLikelihood_exponential {p η δ : ℝ}
    (hp : 0 ≤ p) (hgap : p ≤ 1 - δ) (hη : 0 ≤ η) (hηδ : η < δ) (N : ℕ) :
    noisyLikelihood p η N ≤ Real.exp (-((δ - η) ^ 2 / (4 * δ)) * N) := by
  have hδ : 0 < δ := hη.trans_lt hηδ
  have hp1 : p ≤ 1 := by linarith
  let t := (δ - η) / (2 * δ)
  have ht : 0 ≤ t := (div_pos (sub_pos.mpr hηδ) (by positivity)).le
  have htm : δ * t = (δ - η) / 2 := by
    dsimp [t]
    field_simp
    ring
  have hden : 0 < 1 + t := by linarith
  have hrec : 1 / (1 + t) ≤ 1 - t + t ^ 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg (sq_nonneg t) ht]
  have he : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
    rw [Real.exp_neg, ← one_div]
    exact (div_le_div_of_nonneg_left zero_le_one hden
      (by simpa [add_comm] using Real.add_one_le_exp t)).trans hrec
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hu : p + (1 - p) * Real.exp (-t) ≤ 1 - δ * t * (1 - t) := by
    have h₁ := mul_le_mul_of_nonneg_right (show δ ≤ 1 - p by linarith)
      (sub_nonneg.mpr he1)
    have h₂ := mul_le_mul_of_nonneg_left he hδ.le
    nlinarith
  have hu0 : 0 ≤ p + (1 - p) * Real.exp (-t) :=
    add_nonneg hp (mul_nonneg (sub_nonneg.mpr hp1) (Real.exp_pos _).le)
  have hu' : p + (1 - p) * Real.exp (-t) ≤ Real.exp (-(δ * t * (1 - t))) :=
    hu.trans (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(δ * t * (1 - t))))
  refine (noisyLikelihood_chernoff hp hp1 ht N).trans ?_
  calc
    _ ≤ Real.exp (t * (η * N)) * Real.exp (-(δ * t * (1 - t))) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu' N) (Real.exp_pos _).le
    _ = Real.exp (-((δ - η) ^ 2 / (4 * δ)) * N) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hc : t * ((δ - η) / 2) = (δ - η) ^ 2 / (4 * δ) := by
        dsimp [t]
        ring
      rw [← hc]
      calc
        _ = (t * (η - δ + δ * t)) * N := by ring
        _ = _ := by rw [htm]; ring

/-- The actual prior reweighted by binomial acceptance likelihood. -/
noncomputable def noisyPosterior {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good] (η : ℝ) (N : ℕ) : ℝ :=
  worldPosterior μ (fun w => noisyLikelihood (p w) η N) good 1

theorem noisyPosterior_deficit {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp : ∀ w, 0 ≤ p w) (hp1 : ∀ w, p w ≤ 1)
    (hG : 0 < priorMass μ good) (hgood : ∀ w, good w → p w = 1)
    {η δ : ℝ} (hη : 0 ≤ η) (hgap : η < δ) (hbad : ∀ w, ¬ good w → p w ≤ 1 - δ)
    (N : ℕ) :
    0 ≤ 1 - noisyPosterior μ p good η N ∧
      1 - noisyPosterior μ p good η N ≤
        (priorMass μ (fun w => ¬ good w) / priorMass μ good) *
          Real.exp (-((δ - η) ^ 2 / (4 * δ)) * N) := by
  simpa [noisyPosterior] using
    worldPosterior_deficit μ (fun w => noisyLikelihood (p w) η N) good hμ
      (fun w => noisyLikelihood_nonneg (hp w) (hp1 w) N) hG _
      (fun w hw => by simpa only [hgood w hw] using noisyLikelihood_perfect hη N)
      (fun w hw => noisyLikelihood_exponential (hp w) (hbad w hw) hη hgap N) 1

theorem noisyPosterior_tendsto_one {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp : ∀ w, 0 ≤ p w) (hp1 : ∀ w, p w ≤ 1)
    (hG : 0 < priorMass μ good) (hgood : ∀ w, good w → p w = 1)
    {η δ : ℝ} (hη : 0 ≤ η) (hgap : η < δ) (hbad : ∀ w, ¬ good w → p w ≤ 1 - δ) :
    Tendsto (fun N : ℕ => noisyPosterior μ p good η N) atTop (nhds 1) := by
  let c := (δ - η) ^ 2 / (4 * δ)
  have hδ : 0 < δ := hη.trans_lt hgap
  have hc : 0 < c := div_pos (sq_pos_of_pos (sub_pos.mpr hgap)) (by positivity)
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le hr
  have htail : Tendsto (fun N : ℕ => (priorMass μ (fun w => ¬ good w) / priorMass μ good) *
      Real.exp (-c * N)) atTop (nhds 0) := by
    simp_rw [show ∀ N : ℕ, -c * (N : ℝ) = (N : ℝ) * -c from fun _ => mul_comm _ _,
      Real.exp_nat_mul]
    simpa only [mul_zero] using hpow.const_mul (priorMass μ (fun w => ¬ good w) / priorMass μ good)
  have hdef : Tendsto (fun N : ℕ => 1 - noisyPosterior μ p good η N) atTop (nhds 0) :=
    squeeze_zero
      (fun N => (noisyPosterior_deficit μ p good hμ hp hp1 hG hgood hη hgap hbad N).1)
      (fun N => (noisyPosterior_deficit μ p good hμ hp hp1 hG hgood hη hgap hbad N).2) htail
  convert (tendsto_const_nhds (x := (1 : ℝ))).sub hdef using 1
  · funext N
    ring
  · norm_num

theorem noisyDAGPosterior_tendsto_one {V W : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W]
    (edge : W → V → V → Prop) (hirr : ∀ w v, ¬ edge w v v)
    [DecidablePred (fun w => DAG (edge w))]
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1)
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hG : 0 < priorMass μ (fun w => DAG (edge w))) {η : ℝ}
    (hη : 0 ≤ η) (hgap : η < q 0 / (2 * (Fintype.card V : ℝ)) ^ Fintype.card V) :
    Tendsto (fun N => noisyPosterior μ (fun w => operationalSuccess (edge w) q)
      (fun w => DAG (edge w)) η N) atTop (nhds 1) :=
  noisyPosterior_tendsto_one μ _ _ hμ
    (fun w => operationalSuccess_nonneg (edge w) q hq)
    (fun w => operationalSuccess_le_one (edge w) q hq hsum) hG
    (fun w hw => operationalSuccess_dag (edge w) hw q hsum) hη hgap
    (fun w hw => operationalSuccess_non_dag_bound (edge w) (hirr w) hw q hq hsum)

end TongWorld.TemporalSelection
