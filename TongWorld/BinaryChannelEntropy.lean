import TongWorld.RecordInformation
import TongWorld.RandomAccessSampling

/-! # The actual binary channel entropy in information causality -/
namespace TongWorld
open scoped BigOperators

noncomputable def binarySymmetricJoint (q : ℝ) (x y : Bool) : ℝ :=
  if x = y then q/2 else (1-q)/2

/-- Push forward a fair requested bit and the actual independent path-noise
law through the proved XOR decoder. -/
noncomputable def recursiveChannelJoint (n : ℕ) (E : ℝ) (x y : Bool) : ℝ :=
  (∑ e : Fin n → Bool, if Bool.xor x (RandomAccessProtocol.parity e) = y
    then RandomAccessProtocol.noiseLaw E e else 0) / 2

theorem recursiveChannelJoint_eq (n : ℕ) (E : ℝ) :
    recursiveChannelJoint n E = binarySymmetricJoint ((1+E^n)/2) := by
  have hf := RandomAccessProtocol.independent_parity_success n E
  have ht : (∑ e : Fin n → Bool, if RandomAccessProtocol.parity e = true
      then RandomAccessProtocol.noiseLaw E e else 0) = (1-E^n)/2 := by
    have hsum : (∑ e : Fin n → Bool, if RandomAccessProtocol.parity e = false
        then RandomAccessProtocol.noiseLaw E e else 0) +
        (∑ e : Fin n → Bool, if RandomAccessProtocol.parity e = true
        then RandomAccessProtocol.noiseLaw E e else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      convert RandomAccessProtocol.noiseLaw_normalized n E using 1
      apply Finset.sum_congr rfl
      intro e _
      cases RandomAccessProtocol.parity e <;> simp
    linarith
  have hbool (x y b : Bool) : Bool.xor x b = y ↔ b = Bool.xor x y := by
    cases x <;> cases y <;> cases b <;> decide
  funext x y
  unfold recursiveChannelJoint
  simp_rw [hbool]
  cases x <;> cases y <;>
    norm_num only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      binarySymmetricJoint, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] <;>
    simp only [hf, ht]
  all_goals ring

/-- The actual recursive decoder joint law, summing errors at every box.
`t x` may contain arbitrary other input bits and Alice outcomes. The theorem
below requires only that its requested input equals the fair bit x. -/
noncomputable def sampledRecursiveChannelJoint (n : ℕ)
    (t : Bool → RandomAccessProtocol.Tree n) (y : Fin n → Bool) (E : ℝ)
    (x b : Bool) : ℝ :=
  (∑ e : RandomAccessProtocol.NoiseNode n → Bool,
    if RandomAccessProtocol.decode (RandomAccessProtocol.resample (t x) e) y
      (RandomAccessProtocol.message (RandomAccessProtocol.resample (t x) e)) = b
    then RandomAccessProtocol.productNoise E e else 0) / 2

theorem sampledRecursiveChannelJoint_eq (n : ℕ)
    (t : Bool → RandomAccessProtocol.Tree n) (y : Fin n → Bool) (E : ℝ)
    (hselected : ∀ x, RandomAccessProtocol.selected (t x) y = x) :
    sampledRecursiveChannelJoint n t y E = recursiveChannelJoint n E := by
  rw [recursiveChannelJoint_eq]
  funext x b
  have hs := RandomAccessProtocol.sampled_recursive_success n (t x) y E
  rw [hselected x] at hs
  unfold sampledRecursiveChannelJoint binarySymmetricJoint
  by_cases h : x = b
  · subst b
    rw [if_pos rfl, hs]
  · rw [if_neg h]
    have hp : (∑ e : RandomAccessProtocol.NoiseNode n → Bool,
        if RandomAccessProtocol.decode (RandomAccessProtocol.resample (t x) e) y
          (RandomAccessProtocol.message (RandomAccessProtocol.resample (t x) e)) = b
        then RandomAccessProtocol.productNoise E e else 0) +
        (∑ e : RandomAccessProtocol.NoiseNode n → Bool,
        if RandomAccessProtocol.decode (RandomAccessProtocol.resample (t x) e) y
          (RandomAccessProtocol.message (RandomAccessProtocol.resample (t x) e)) = x
        then RandomAccessProtocol.productNoise E e else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      convert RandomAccessProtocol.productNoise_normalized
        (I := RandomAccessProtocol.NoiseNode n) E using 1
      apply Finset.sum_congr rfl
      intro e _
      generalize RandomAccessProtocol.decode (RandomAccessProtocol.resample (t x) e) y
        (RandomAccessProtocol.message (RandomAccessProtocol.resample (t x) e)) = d
      cases x <;> cases b <;> cases d <;> simp_all
    rw [hs] at hp
    linarith

theorem binarySymmetricJoint_marginals (q : ℝ) (x y : Bool) :
    (∑ y' : Bool, binarySymmetricJoint q x y') = 1/2 ∧
      (∑ x' : Bool, binarySymmetricJoint q x' y) = 1/2 := by
  cases x <;> cases y <;> constructor <;>
    norm_num [binarySymmetricJoint, Fintype.sum_bool] <;> ring

theorem binarySymmetricJoint_probability (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∀ x y, 0 ≤ binarySymmetricJoint q x y) ∧
      (∑ x : Bool, ∑ y : Bool, binarySymmetricJoint q x y) = 1 := by
  have hq0 : 0 ≤ 1-q := sub_nonneg.mpr hq'
  constructor
  · intro x y
    unfold binarySymmetricJoint
    split_ifs <;> positivity
  · simp_rw [(binarySymmetricJoint_marginals q _ false).1]
    norm_num

theorem binarySymmetricJoint_entropy (q : ℝ) :
    jointEntropy (binarySymmetricJoint q) = Real.log 2 + Real.binEntropy q := by
  have hh : Real.negMulLog ((1:ℝ)/2) = Real.log 2 / 2 := by
    simp [Real.negMulLog, Real.log_div]
    ring
  simp only [jointEntropy, Fintype.sum_bool, binarySymmetricJoint]
  norm_num only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
  rw [show q/2 = q*((1:ℝ)/2) by ring,
    show (1-q)/2 = (1-q)*((1:ℝ)/2) by ring]
  simp only [Real.negMulLog_mul, hh, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- Mutual information is calculated from both actual marginals and the
actual joint entropy, in nats. Deterministic q=0,1 are included. -/
theorem binarySymmetricJoint_information (q : ℝ) :
    jointMutualInformation (binarySymmetricJoint q) = Real.log 2 - Real.binEntropy q := by
  unfold jointMutualInformation
  simp_rw [(binarySymmetricJoint_marginals q _ false).1,
    (binarySymmetricJoint_marginals q false _).2]
  rw [binarySymmetricJoint_entropy]
  norm_num [Real.negMulLog, Real.log_div]
  ring

/-- Information causality stated for the actual reconstructed binary-channel
joint laws implies the entropy budget used by the correlation proof. -/
theorem actual_channel_information_causality (E : ℝ) (hE : |E| ≤ 1)
    (hIC : ∀ k : ℕ, (∑ _i : Fin (2^k),
      jointMutualInformation (binarySymmetricJoint ((1+E^k)/2)) / Real.log 2) ≤ 1) :
    (4*E)^2 ≤ 8 := by
  apply information_causality_from_binary_entropy E hE
  intro k
  have h := hIC k
  simp only [binarySymmetricJoint_information, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  simpa only [sub_div, div_self hl] using h

/-- The same operational hypothesis applied directly to the constructed
fair-input / actual-noise pushforward, rather than a stipulated channel law. -/
theorem recursive_channel_information_causality (E : ℝ) (hE : |E| ≤ 1)
    (hIC : ∀ k : ℕ, (∑ _i : Fin (2^k),
      jointMutualInformation (recursiveChannelJoint k E) / Real.log 2) ≤ 1) :
    (4*E)^2 ≤ 8 := by
  apply actual_channel_information_causality E hE
  intro k
  simpa only [recursiveChannelJoint_eq] using hIC k

end TongWorld
