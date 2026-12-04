import TongWorld.EndogenousGeometryAndOS

/-! # Phase information in finite quantum states -/

namespace TongWorld

open Matrix
open scoped BigOperators Matrix

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]

def classicalDensity (p : C → ℝ) : Matrix C C ℂ := Matrix.diagonal fun c => (p c : ℂ)

def phaseState (p φ : C → ℝ) (c : C) : ℂ :=
  (Real.sqrt (p c) : ℂ) * Complex.exp (Complex.I * (φ c : ℂ))

def quantumDensity (p φ : C → ℝ) : Matrix C C ℂ :=
  Matrix.of fun i j => phaseState p φ i * star (phaseState p φ j)

omit [Fintype C] [DecidableEq C] in
private theorem phaseState_norm_sq (p φ : C → ℝ) (hp : ∀ c, 0 ≤ p c) (c : C) :
    phaseState p φ c * star (phaseState p φ c) = (p c : ℂ) := by
  simp only [phaseState, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, neg_mul]
  rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (hp c)]

theorem diagonal_statistics_identical (p φ : C → ℝ) (hp : ∀ c, 0 ≤ p c) (d : C → ℂ) :
    Matrix.trace (classicalDensity p * Matrix.diagonal d) =
      Matrix.trace (quantumDensity p φ * Matrix.diagonal d) := by
  simp only [Matrix.trace, Matrix.diag_apply, classicalDensity, quantumDensity,
    Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.of_apply, phaseState_norm_sq p φ hp]

theorem classical_vs_quantum_purity_gap (p φ : C → ℝ) (hp : ∀ c, 0 ≤ p c)
    (hs : ∑ c, p c = 1) :
    Matrix.trace (quantumDensity p φ * quantumDensity p φ) = 1 ∧
    ((∃ c₁ c₂, c₁ ≠ c₂ ∧ 0 < p c₁ ∧ 0 < p c₂) →
      (Matrix.trace (classicalDensity p * classicalDensity p)).re < 1) := by
  have hsC : (∑ c, (p c : ℂ)) = 1 := by exact_mod_cast hs
  have hproj : quantumDensity p φ * quantumDensity p φ = quantumDensity p φ := by
    ext i j
    simp only [Matrix.mul_apply, quantumDensity, Matrix.of_apply]
    calc
      _ = ∑ c, (phaseState p φ i * star (phaseState p φ j)) * (p c : ℂ) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [← phaseState_norm_sq p φ hp c]
        ring
      _ = _ := by rw [← Finset.mul_sum, hsC, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hproj]
    simpa only [Matrix.trace, Matrix.diag_apply, quantumDensity, Matrix.of_apply,
      phaseState_norm_sq p φ hp] using hsC
  rintro ⟨i, j, hij, hi, hj⟩
  have hp₁ (c) : p c ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ c)
  have hi₁ : p i < 1 := by
    have hsub : ({i,j} : Finset C) ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := p) (fun k _ _ => hp k)
    simp [hij, hs] at h
    linarith
  have hlt : ∑ c, p c * p c < ∑ c, p c := by
    apply Finset.sum_lt_sum
    · exact fun c _ => mul_le_of_le_one_right (hp c) (hp₁ c)
    · exact ⟨i, Finset.mem_univ _, mul_lt_of_lt_one_right hi hi₁⟩
  rw [hs] at hlt
  simpa [Matrix.trace, classicalDensity, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re] using hlt

def phaseSwap (i j : C) : Matrix C C ℂ :=
  Matrix.of fun a b => (if a = i ∧ b = j then 1 else 0) +
    (if a = j ∧ b = i then 1 else 0)

private theorem trace_mul_phaseSwap (M : Matrix C C ℂ) (i j : C) :
    Matrix.trace (M * phaseSwap i j) = M j i + M i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, phaseSwap, Matrix.of_apply,
    mul_add, Finset.sum_add_distrib]
  congr 1 <;> simp [ite_and, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

omit [Fintype C] in
theorem phaseSwap_hermitian (i j : C) : (phaseSwap i j).IsHermitian := by
  ext a b
  simp [phaseSwap, and_comm, add_comm]

theorem off_diagonal_phase_witness (p φ : C → ℝ) {i j : C} (hij : i ≠ j)
    (hi : 0 < p i) (_hj : 0 < p j) (hφi : φ i = 0) (hφj : φ j = Real.pi) :
    Matrix.trace (classicalDensity p * phaseSwap i j) = 0 ∧
    Matrix.trace (quantumDensity p 0 * phaseSwap i j) = 2 * (Real.sqrt (p i*p j) : ℂ) ∧
    Matrix.trace (quantumDensity p φ * phaseSwap i j) = -2 * (Real.sqrt (p i*p j) : ℂ) := by
  have hp := Real.sqrt_mul hi.le (p j)
  have hphase : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  simp only [trace_mul_phaseSwap]
  refine ⟨by simp [classicalDensity, hij, Ne.symm hij], ?_, ?_⟩
  · simp [quantumDensity, phaseState, hp]
    ring
  · simp [quantumDensity, phaseState, hφi, hφj, hphase, hp]
    ring

def logicalX : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

def logicalZ : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]

def toricLoopState : Fin 2 → ℂ := phaseState (fun _ => 1/2) 0
def semionLoopState : Fin 2 → ℂ := phaseState (fun _ => 1/2) ![0,Real.pi]

theorem toric_vs_double_semion_obstruction :
    (∀ i, toricLoopState i * star (toricLoopState i) = (1/2 : ℂ) ∧
      semionLoopState i * star (semionLoopState i) = (1/2 : ℂ)) ∧
    (∑ i, star (toricLoopState i) * semionLoopState i) = 0 ∧
    logicalX.mulVec toricLoopState = toricLoopState ∧
    logicalX.mulVec semionLoopState = -semionLoopState := by
  have hphase : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  let a : ℂ := ↑(Real.sqrt (1/2))
  have hT : toricLoopState = ![a,a] := by
    funext i
    fin_cases i <;> simp [toricLoopState, phaseState, a]
  have hS : semionLoopState = ![a,-a] := by
    funext i
    fin_cases i <;> simp [semionLoopState, phaseState, a, hphase]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    constructor <;> simpa [toricLoopState, semionLoopState] using
      (phaseState_norm_sq (fun _ : Fin 2 => 1/2) _ (fun _ => by norm_num) i)
  · simp [hT, hS, Fin.sum_univ_two]
  · rw [hT]
    funext i
    fin_cases i <;> simp [logicalX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hS]
    funext i
    fin_cases i <;> simp [logicalX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def LocallyIndistinguishable {D : Type*} [Fintype D] (P O : Matrix D D ℂ) : Prop :=
  ∃ c : ℂ, P * O * P = c • P

def ghzCodeProjector : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1,0,0,1]
def ghzFirstZ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1,1,-1,-1]

theorem ghz_fails_local_indistinguishability :
    ¬ LocallyIndistinguishable ghzCodeProjector ghzFirstZ := by
  rintro ⟨c, h⟩
  have h₀ := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  have h₃ := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 3 3) h
  have h₀' : (1 : ℂ) = c := by
    simpa [ghzCodeProjector, ghzFirstZ, Matrix.mul_diagonal] using h₀
  have h₃' : (-1 : ℂ) = c := by
    simpa [ghzCodeProjector, ghzFirstZ, Matrix.mul_diagonal,
      show (3 : Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) by decide] using h₃
  rw [← h₀'] at h₃'
  exact (by norm_num : (-1 : ℂ) ≠ 1) h₃'

theorem wilson_loop_semionic_anticommutation :
    logicalX * logicalZ = -(logicalZ * logicalX) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [logicalX, logicalZ, Matrix.mul_apply, Fin.sum_univ_two]

private def flipBasis (mask : ℕ) (a : Fin 16) : Fin 16 := ⟨(a.val ^^^ mask) % 16, by omega⟩

private def flipMatrix (f : Fin 16 → Fin 16) : Matrix (Fin 16) (Fin 16) ℚ :=
  Matrix.of fun a b => if a = f b then 1 else 0

private def codeXQ (i : Fin 4) : Matrix (Fin 16) (Fin 16) ℚ :=
  flipMatrix (flipBasis (2^i.val))

private def siteSign (i : Fin 4) (a : Fin 16) : ℚ :=
  if a.val.testBit i.val then -1 else 1

private def codeZQ (i : Fin 4) : Matrix (Fin 16) (Fin 16) ℚ :=
  Matrix.diagonal (siteSign i)

private def allSign (a : Fin 16) : ℚ :=
  if (Bool.xor (Bool.xor (a.val.testBit 0) (a.val.testBit 1))
      (Bool.xor (a.val.testBit 2) (a.val.testBit 3)))
    then -1 else 1

private def xxxxQ : Matrix (Fin 16) (Fin 16) ℚ := flipMatrix (flipBasis 15)
private def zzzzQ : Matrix (Fin 16) (Fin 16) ℚ := Matrix.diagonal allSign

private def projectorQ : Matrix (Fin 16) (Fin 16) ℚ :=
  (1/4 : ℚ) • ((1 + xxxxQ) * (1 + zzzzQ))

private def complexifyCode : Matrix (Fin 16) (Fin 16) ℚ →+* Matrix (Fin 16) (Fin 16) ℂ :=
  (Rat.castHom ℂ).mapMatrix

def fourQubitX (i : Fin 4) : Matrix (Fin 16) (Fin 16) ℂ := complexifyCode (codeXQ i)
def fourQubitZ (i : Fin 4) : Matrix (Fin 16) (Fin 16) ℂ := complexifyCode (codeZQ i)
def fourQubitProjector : Matrix (Fin 16) (Fin 16) ℂ := complexifyCode projectorQ

private theorem mul_flip (M : Matrix (Fin 16) (Fin 16) ℚ) (f : Fin 16 → Fin 16)
    (a b : Fin 16) : (M * flipMatrix f) a b = M a (f b) := by
  simp [Matrix.mul_apply, flipMatrix, mul_ite, Finset.sum_ite_eq']

private theorem flip_diagonal_sign {f : Fin 16 → Fin 16} {d : Fin 16 → ℚ} {c : ℚ}
    (h : ∀ b, d (f b) = c * d b) :
    Matrix.diagonal d * flipMatrix f = c • (flipMatrix f * Matrix.diagonal d) := by
  ext a b
  by_cases he : a = f b
  · subst a
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, flipMatrix, h]
  · simp [Matrix.diagonal_mul, Matrix.mul_diagonal, flipMatrix, he]

private theorem flip_all_involutive : ∀ a, flipBasis 15 (flipBasis 15 a) = a := by decide
private theorem flip_all_no_fixed : ∀ a, a ≠ flipBasis 15 a := by decide
private theorem allSign_sq : ∀ a, allSign a * allSign a = 1 := by decide +kernel
private theorem allSign_flip_all : ∀ a, allSign (flipBasis 15 a) = 1 * allSign a := by decide +kernel
private theorem allSign_flip_site :
    ∀ (i : Fin 4) a, allSign (flipBasis (2^i.val) a) = (-1) * allSign a := by decide +kernel
private theorem siteSign_flip_all :
    ∀ (i : Fin 4) a, siteSign i (flipBasis 15 a) = (-1) * siteSign i a := by decide +kernel

private theorem compress_anticommuting {R : Type*} [Ring R] (P O S : R)
    (hPS : P*S = P) (hSP : S*P = P) (hSO : S*O = -(O*S))
    (h₂ : ∀ x : R, x = -x → x = 0) : P*O*P = 0 := by
  apply h₂
  calc
    P*O*P = (P*S)*O*P := by rw [hPS]
    _ = P*(S*O)*P := by rw [mul_assoc P S O]
    _ = -(P*O*P) := by rw [hSO, mul_neg, neg_mul, ← mul_assoc P O S, mul_assoc (P*O) S P, hSP]

private theorem fourQubit_stabilizer_identities :
    projectorQ * projectorQ = projectorQ ∧
    projectorQ.transpose = projectorQ ∧
    projectorQ.trace = 4 ∧
    projectorQ * zzzzQ = projectorQ ∧ zzzzQ * projectorQ = projectorQ ∧
    projectorQ * xxxxQ = projectorQ ∧ xxxxQ * projectorQ = projectorQ ∧
    (∀ i, zzzzQ * codeXQ i = -(codeXQ i * zzzzQ)) ∧
    (∀ i, xxxxQ * codeZQ i = -(codeZQ i * xxxxQ)) := by
  have hx : xxxxQ * xxxxQ = 1 := by
    ext a b
    rw [xxxxQ, mul_flip]
    simp [flipMatrix, flip_all_involutive, Matrix.one_apply]
  have hz : zzzzQ * zzzzQ = 1 := by
    rw [zzzzQ, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h, allSign_sq]
  have hc : zzzzQ * xxxxQ = xxxxQ * zzzzQ := by
    simpa [xxxxQ, zzzzQ] using flip_diagonal_sign allSign_flip_all
  have hX : xxxxQ.transpose = xxxxQ := by
    ext a b
    have h : b = flipBasis 15 a ↔ a = flipBasis 15 b := by
      constructor <;> rintro rfl <;> simp [flip_all_involutive]
    simp [xxxxQ, flipMatrix, h]
  have hZ : zzzzQ.transpose = zzzzQ := by simp [zzzzQ]
  let K := (1 + xxxxQ) * (1 + zzzzQ)
  have hKZ : K * zzzzQ = K := by simp [K, mul_assoc, add_mul, hz, add_comm]
  have hcomm : (1 + zzzzQ) * (1 + xxxxQ) = (1 + xxxxQ) * (1 + zzzzQ) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hc]
    abel
  have hZK : zzzzQ * K = K := by
    have hh : zzzzQ * (1 + xxxxQ) = (1 + xxxxQ) * zzzzQ := by
      simp [mul_add, add_mul, hc]
    unfold K
    rw [← mul_assoc, hh, mul_assoc]
    simp [mul_add, hz, add_comm]
  have hXK : xxxxQ * K = K := by
    simp [K, ← mul_assoc, mul_add, hx, add_comm]
  have hKX : K * xxxxQ = K := by
    have hh : (1 + zzzzQ) * xxxxQ = xxxxQ * (1 + zzzzQ) := by
      simp [mul_add, add_mul, hc]
    unfold K
    rw [mul_assoc, hh, ← mul_assoc]
    simp [add_mul, hx, add_comm]
  have hT : projectorQ.transpose = projectorQ := by
    simp only [projectorQ, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_add,
      Matrix.transpose_one, hX,hZ]
    rw [hcomm]
  have hTr : projectorQ.trace = 4 := by
    rw [show projectorQ.trace = (1/4 : ℚ) * ∑ a : Fin 16, (1 + allSign a) by
      unfold Matrix.trace projectorQ
      simp only [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change (1/4 : ℚ) * ((1+xxxxQ) * (1+zzzzQ)) a a = _
      simp [mul_add, zzzzQ, Matrix.mul_diagonal, xxxxQ, flipMatrix, flip_all_no_fixed]]
    have hs : (∑ a : Fin 16, (1 + allSign a)) = 16 := by decide +kernel
    rw [hs]
    norm_num
  refine ⟨?_, hT, hTr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((1/4 : ℚ) • K) * ((1/4 : ℚ) • K) = (1/4 : ℚ) • K
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hKK : K * K = (4 : ℚ) • K := by
      calc
        K * K = (K * (1+xxxxQ)) * (1+zzzzQ) := (mul_assoc _ _ _).symm
        _ = (K+K) * (1+zzzzQ) := congrArg (fun L => L * (1+zzzzQ)) (by
          rw [mul_add K 1 xxxxQ, mul_one, hKX])
        _ = (4 : ℚ) • K := by
          have hsum : (K+K)*zzzzQ = K+K := by rw [add_mul K K zzzzQ, hKZ]
          rw [mul_add (K+K) 1 zzzzQ, mul_one, hsum]
          module
    rw [hKK, smul_smul]
    norm_num
  · simpa [projectorQ, ← smul_mul_assoc, K] using congrArg ((1/4 : ℚ) • ·) hKZ
  · simpa [projectorQ, ← mul_smul_comm, K] using congrArg ((1/4 : ℚ) • ·) hZK
  · simpa [projectorQ, ← smul_mul_assoc, K] using congrArg ((1/4 : ℚ) • ·) hKX
  · simpa [projectorQ, ← mul_smul_comm, K] using congrArg ((1/4 : ℚ) • ·) hXK
  · intro i
    simpa [zzzzQ, codeXQ] using flip_diagonal_sign (allSign_flip_site i)
  · intro i
    have h : codeZQ i * xxxxQ = -(xxxxQ * codeZQ i) := by
      simpa [xxxxQ, codeZQ] using flip_diagonal_sign (siteSign_flip_all i)
    rw [h, neg_neg]

theorem four_qubit_stabilizer_projector :
    fourQubitProjector * fourQubitProjector = fourQubitProjector ∧
    fourQubitProjector.IsHermitian ∧ fourQubitProjector.trace = 4 := by
  obtain ⟨hP, hT, hTr, _⟩ := fourQubit_stabilizer_identities
  refine ⟨?_, ?_, ?_⟩
  · simpa only [fourQubitProjector, map_mul] using congrArg complexifyCode hP
  · ext a b
    have h := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℚ => M a b) hT
    change projectorQ b a = projectorQ a b at h
    simp [fourQubitProjector, complexifyCode, h]
  · have h := congrArg (Rat.castHom ℂ) hTr
    simpa [fourQubitProjector, complexifyCode, Matrix.trace, Matrix.diag_apply, map_sum] using h

theorem repetition_phase_vs_toric_code_witness :
    ¬LocallyIndistinguishable ghzCodeProjector ghzFirstZ ∧
    ∀ i : Fin 4, fourQubitProjector * fourQubitX i * fourQubitProjector = 0 ∧
      fourQubitProjector * fourQubitZ i * fourQubitProjector = 0 ∧
      LocallyIndistinguishable fourQubitProjector (fourQubitX i) ∧
      LocallyIndistinguishable fourQubitProjector (fourQubitZ i) := by
  obtain ⟨_, _, _, hPZ, hZP, hPX, hXP, hX, hZ⟩ := fourQubit_stabilizer_identities
  refine ⟨ghz_fails_local_indistinguishability, fun i => ?_⟩
  have hz (M : Matrix (Fin 16) (Fin 16) ℚ) (h : M = -M) : M = 0 := by
    ext a b
    have hh : M a b = -(M a b) := congrArg (fun N : Matrix (Fin 16) (Fin 16) ℚ => N a b) h
    change M a b = (0 : ℚ)
    linarith
  have hx := compress_anticommuting projectorQ (codeXQ i) zzzzQ hPZ hZP (hX i) hz
  have hy := compress_anticommuting projectorQ (codeZQ i) xxxxQ hPX hXP (hZ i) hz
  have hx' : fourQubitProjector * fourQubitX i * fourQubitProjector = 0 := by
    simpa only [fourQubitProjector, fourQubitX, map_mul, map_zero] using congrArg complexifyCode hx
  have hy' : fourQubitProjector * fourQubitZ i * fourQubitProjector = 0 := by
    simpa only [fourQubitProjector, fourQubitZ, map_mul, map_zero] using congrArg complexifyCode hy
  exact ⟨hx', hy', ⟨0, by simpa using hx'⟩, ⟨0, by simpa using hy'⟩⟩

end

end TongWorld
