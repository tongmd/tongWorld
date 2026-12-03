import TongWorld.ModularHierarchySelection

/-! Uniform finite-size bounds and joint limits, and the obstruction to
tournament-valued quotients of a nested edge filtration. -/
namespace TongWorld.TemporalSelection

open scoped BigOperators Classical
open Filter

noncomputable def uniformPrior (n : ℕ) (_ : TournamentWorld n) : ℝ :=
  1 / (Fintype.card (TournamentWorld n) : ℝ)

noncomputable def deltaZero (n : ℕ) (b : Fin (n + 1)) : ℝ :=
  if b = 0 then 1 else 0

private theorem deltaZero_nonneg (n : ℕ) (b : Fin (n + 1)) : 0 ≤ deltaZero n b := by
  unfold deltaZero
  split_ifs <;> norm_num

private theorem deltaZero_sum (n : ℕ) : ∑ b, deltaZero n b = 1 := by
  simp [deltaZero]

private theorem deltaZero_zero (n : ℕ) : deltaZero n 0 = 1 := by simp [deltaZero]

noncomputable def modularGap (n : ℕ) : ℝ := (53 / 108 : ℝ) / (n : ℝ)^3

noncomputable def modularThreshold (n m : ℕ) : ℝ :=
  1 - (1 - 1 / (2 * (n : ℝ)^3)) ^ m

private theorem uniform_nonneg (n : ℕ) (w : TournamentWorld n) : 0 ≤ uniformPrior n w := by
  unfold uniformPrior
  positivity

private theorem uniform_modular_support {n m : ℕ} (hm : 3 * m ≤ n) :
    1 / (Fintype.card (TournamentWorld n) : ℝ) ≤
      priorMass (uniformPrior n) (fun w => ModularTournament (tournamentEdge w) m) := by
  let edge := @modularTournamentEdge m n
  have he : (fun u v => decide (edge u v) = true) = edge := by
    funext u v
    simp
  let w : TournamentWorld n := ⟨fun u v => decide (edge u v),
    he.symm ▸ (modularTournament_exists n m hm).1⟩
  have hw : ModularTournament (tournamentEdge w) m := by
    change ModularTournament (fun u v => decide (edge u v) = true) m
    rw [he]
    exact modularTournament_exists n m hm
  unfold priorMass
  exact (show 1 / (Fintype.card (TournamentWorld n) : ℝ) =
      (if ModularTournament (tournamentEdge w) m then uniformPrior n w else 0) by
        simp [hw, uniformPrior]).le.trans
    (Finset.single_le_sum (f := fun x => if ModularTournament (tournamentEdge x) m then
      uniformPrior n x else 0) (fun x _ => by dsimp only; split_ifs <;> simp [uniform_nonneg])
      (Finset.mem_univ w))

private theorem uniform_loser_odds {n : ℕ} {good : TournamentWorld n → Prop}
    (hg : 1 / (Fintype.card (TournamentWorld n) : ℝ) ≤ priorMass (uniformPrior n) good) :
    0 < priorMass (uniformPrior n) good ∧
      priorMass (uniformPrior n) (fun w => ¬good w) / priorMass (uniformPrior n) good ≤
        (2 : ℝ) ^ (n * (n - 1) / 2) := by
  let C : ℝ := Fintype.card (TournamentWorld n)
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Fintype.card_pos
  have hg' := (one_div_pos.mpr hC).trans_le hg
  refine ⟨hg', ?_⟩
  have hl : priorMass (uniformPrior n) (fun w => ¬good w) ≤ 1 := by
    calc
      _ ≤ ∑ w : TournamentWorld n, uniformPrior n w := by
        apply Finset.sum_le_sum
        intro w _
        split_ifs <;> simp [uniform_nonneg]
      _ = 1 := by simp [uniformPrior, ← show (Fintype.card (TournamentWorld n) : ℝ) = C from rfl,
        nsmul_eq_mul, hC.ne']
  have hc : C = (2 : ℝ) ^ (n * (n - 1) / 2) := by
    simp [C, card_tournamentWorld, Nat.choose_two_right]
  rw [← hc, div_le_iff₀ hg']
  exact hl.trans (by nlinarith [mul_le_mul_of_nonneg_left hg hC.le,
    mul_one_div_cancel hC.ne'])

private theorem multibit_gap {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {E : V → V → Prop} (hE : IsTournament E) {m : ℕ} (hm : 1 ≤ m)
    (hn : 3 * m ≤ Fintype.card V) (q : Fin (Fintype.card V + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (hq0 : q 0 = 1)
    {lam : ℝ} (hgap : 0 < min (lam - modularThreshold (Fintype.card V) m)
      (modularGap (Fintype.card V))) (hl : lam ≤ 1) :
    let s := (1 - triangleOddProbability V)^m
    let d := min (lam - modularThreshold (Fintype.card V) m) (modularGap (Fintype.card V))
    0 < s ∧ s ≤ 1 ∧ 0 ≤ d ∧ d ≤ s ∧
      0 ≤ multiBitSuccess E q m lam ∧
      (ModularTournament E m → multiBitSuccess E q m lam = s) ∧
      (¬ ModularTournament E m → multiBitSuccess E q m lam ≤ s - d) := by
  intro s d
  have hsize : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 3 ≤ Fintype.card V by omega)
  have hcube : (27 : ℝ) ≤ (Fintype.card V : ℝ)^3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hsize 3
  have hp : 0 < triangleOddProbability V := by unfold triangleOddProbability; positivity
  have hp1 : triangleOddProbability V < 1 := by
    unfold triangleOddProbability
    rw [div_lt_one (by positivity)]
    linarith
  have hd : d ≤ lam - (1 - s) := min_le_left _ _
  have hl0 : 0 ≤ lam := by
    have hs1 : s ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1.le) (by linarith)
    linarith
  refine ⟨pow_pos (sub_pos.mpr hp1) _, pow_le_one₀ (sub_nonneg.mpr hp1.le)
    (by linarith), hgap.le, by linarith, ?_, ?_, ?_⟩
  · unfold multiBitSuccess
    split_ifs
    · simpa using operationalSuccess_nonneg E q hq
    · exact mul_nonneg (operationalSuccess_nonneg E q hq) (sub_nonneg.mpr hl)
  · intro h
    simp [multiBitSuccess, modularTournament_has_multibit_memory h,
      modularTournament_zero_budget_success h q hq hsum hq0, s]
  · intro h
    unfold multiBitSuccess
    split_ifs with hmem
    · have hmin := min_triangles_rigidity hE
        (fun S hS => multibit_memory_requires_fvs hmem hS)
      have ht : m + 1 ≤ (directedTriangles E).card := by
        have hne : (directedTriangles E).card ≠ m := fun he => h (hmin.2.mp he)
        have := hmin.1
        omega
      obtain ⟨h₁,h₂,_⟩ := excess_triangles_zero_budget_gap hE q hq hsum hq0 hm hn ht
      have h₃ : d ≤ modularGap (Fintype.card V) := min_le_right _ _
      change d ≤ (53 / 108 : ℝ) / (Fintype.card V : ℝ)^3 at h₃
      rw [mul_one]
      linarith
    · calc
        _ ≤ 1 * (1 - lam) := mul_le_mul_of_nonneg_right
          (operationalSuccess_le_one E q hq hsum) (sub_nonneg.mpr hl)
        _ ≤ s - d := by linarith

private theorem uniform_gap_bound {n : ℕ} (score : TournamentWorld n → ℝ)
    (good : TournamentWorld n → Prop)
    (hG : 1 / (Fintype.card (TournamentWorld n) : ℝ) ≤ priorMass (uniformPrior n) good)
    {s d : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hds : d ≤ s)
    (hp : ∀ w, 0 ≤ score w) (hgood : ∀ w, good w → s ≤ score w)
    (hbad : ∀ w, ¬good w → score w ≤ s - d) (N : ℕ) :
    0 ≤ 1 - worldPosterior (uniformPrior n) score good N ∧
      1 - worldPosterior (uniformPrior n) score good N ≤
        (2 : ℝ) ^ (n * (n - 1) / 2) * (1 - d)^N := by
  obtain ⟨hg,hodds⟩ := uniform_loser_odds hG
  have h := worldPosterior_robust_deficit _ score good (uniform_nonneg n) hp hg s (s-d)
    hs hgood hbad N
  have hratio : (s-d)/s ≤ 1-d := by
    rw [div_le_iff₀ hs]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hs1)]
  exact ⟨h.1, h.2.trans (mul_le_mul hodds
    (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hds) hs.le) hratio N)
    (pow_nonneg (div_nonneg (sub_nonneg.mpr hds) hs.le) _) (by positivity))⟩

private theorem geometric_envelope (n N : ℕ) {d : ℝ} (hd : d ≤ 1) :
    (2 : ℝ) ^ (n * (n - 1) / 2) * (1 - d)^N ≤
      Real.exp ((↑(n * (n - 1) / 2) : ℝ) * Real.log 2 - (N : ℝ) * d) := by
  rw [show (↑(n * (n - 1) / 2) : ℝ) * Real.log 2 - (N : ℝ) * d =
    (↑(n * (n - 1) / 2) : ℝ) * Real.log 2 + (N : ℝ) * (-d) by ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hd)
    (by linarith [Real.add_one_le_exp (-d)]) _) (by positivity)

theorem uniform_multimodule_finite_deficit {n m : ℕ} [Nonempty (Fin n)]
    (hm : 1 ≤ m) (hn : 3 * m ≤ n)
    (q : Fin (Fintype.card (Fin n) + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : q 0 = 1) (lam : ℝ)
    (hgap : 0 < min (lam - modularThreshold n m) (modularGap n)) (hl : lam ≤ 1)
    (N : ℕ) :
    let gap := min (lam - modularThreshold n m) (modularGap n)
    let posterior := worldPosterior (uniformPrior n)
      (fun w => multiBitSuccess (tournamentEdge w) q m lam)
      (fun w => ModularTournament (tournamentEdge w) m) N
    0 ≤ 1 - posterior ∧
      1 - posterior ≤ (2 : ℝ) ^ (n * (n - 1) / 2) * (1 - gap)^N ∧
      (2 : ℝ) ^ (n * (n - 1) / 2) * (1 - gap)^N ≤
        Real.exp ((↑(n * (n - 1) / 2) : ℝ) * Real.log 2 - (N : ℝ) * gap) := by
  intro gap posterior
  have h (w : TournamentWorld n) := multibit_gap w.property hm
    (by simpa using hn) q hq hsum hq0 (by simpa using hgap) hl
  obtain ⟨hs,hs1,hd,hds,_⟩ := h (Classical.choice (inferInstance : Nonempty (TournamentWorld n)))
  have hds' : gap ≤ (1 - triangleOddProbability (Fin n))^m := by
    simpa [gap] using hds
  have hb := uniform_gap_bound _ _ (uniform_modular_support hn) hs hs1
    (show 0 ≤ gap from hgap.le) hds' (fun w => (h w).2.2.2.2.1)
    (fun w hw => ((h w).2.2.2.2.2.1 hw).ge)
    (fun w hw => by simpa [gap] using (h w).2.2.2.2.2.2 hw) N
  exact ⟨hb.1, hb.2, geometric_envelope n N (hds'.trans hs1)⟩

private theorem entropy_bound (n : ℕ) :
    (↑(n * (n - 1) / 2) : ℝ) * Real.log 2 ≤ (n : ℝ)^2 := by
  have hn : n * (n - 1) / 2 ≤ n^2 :=
    (Nat.div_le_self _ _).trans (by simpa [pow_two] using (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
  calc
    _ ≤ (↑(n * (n - 1) / 2) : ℝ) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by rw [mul_one]; exact_mod_cast hn

private theorem posterior_limit_of_deficit {P : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 0 ≤ 1 - P n ∧ 1 - P n ≤ Real.exp (-(n : ℝ))) :
    Tendsto P atTop (nhds 1) := by
  have hex : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hz := squeeze_zero' (h.mono fun _ hn => hn.1) (h.mono fun _ hn => hn.2) hex
  simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hz

private theorem cubic_dominates (n : ℕ) (hn : 6 ≤ n) :
    (n : ℝ)^2 - (n : ℝ)^3 ≤ -(n : ℝ) := by
  have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (sq_nonneg (n : ℝ))]

private theorem delta_budget_nonneg (n : ℕ) :
    ∀ b : Fin (Fintype.card (Fin n) + 1), 0 ≤ deltaZero _ b := deltaZero_nonneg _

private theorem modularGap_pos {n : ℕ} (hn : 0 < n) : 0 < modularGap n := by
  unfold modularGap
  positivity

private theorem modular_gap_eq {n m : ℕ} {lam : ℝ}
    (h : modularThreshold n m + modularGap n ≤ lam) :
    min (lam - modularThreshold n m) (modularGap n) = modularGap n :=
  min_eq_right (by linarith)

theorem joint_limit_multimodule_selection (m : ℕ → ℕ) (lam : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n ∧ 3 * m n ≤ n)
    (hlam : ∀ᶠ n in atTop, modularThreshold n (m n) + modularGap n ≤ lam n ∧ lam n ≤ 1) :
    Tendsto (fun n => worldPosterior (uniformPrior n)
      (fun w => multiBitSuccess (tournamentEdge w) (deltaZero _) (m n) (lam n))
      (fun w => ModularTournament (tournamentEdge w) (m n)) (3 * n^6)) atTop (nhds 1) := by
  apply posterior_limit_of_deficit
  filter_upwards [hm, hlam, eventually_ge_atTop (6 : ℕ)] with n hm hl hn
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have he := modular_gap_eq hl.1
  have hb := uniform_multimodule_finite_deficit hm.1 hm.2 (deltaZero _)
    (delta_budget_nonneg n) (deltaZero_sum _) (deltaZero_zero _) (lam n)
    (he.symm ▸ modularGap_pos (by omega)) hl.2 (3 * n^6)
  dsimp only at hb
  rw [he] at hb
  refine ⟨hb.1, hb.2.1.trans (hb.2.2.trans (Real.exp_le_exp.mpr ?_))⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcost : ((3 * n^6 : ℕ) : ℝ) * modularGap n = (53 / 36 : ℝ) * (n : ℝ)^3 := by
    push_cast
    unfold modularGap
    field_simp; ring
  rw [hcost]
  linarith [entropy_bound n, cubic_dominates n hn,
    show 0 ≤ (17 / 36 : ℝ) * (n : ℝ)^3 by positivity]

theorem joint_limit_modules_and_depth_diverge (m : ℕ → ℕ) (lam : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n ∧ 3 * m n ≤ n)
    (hlam : ∀ᶠ n in atTop, modularThreshold n (m n) + modularGap n ≤ lam n ∧ lam n ≤ 1)
    (hgrowth : Tendsto m atTop atTop) :
    Tendsto (fun n => worldPosterior (uniformPrior n)
      (fun w => multiBitSuccess (tournamentEdge w) (deltaZero _) (m n) (lam n))
      (fun w => ModularTournament (tournamentEdge w) (m n)) (3 * n^6)) atTop (nhds 1) ∧
    Tendsto m atTop atTop ∧ Tendsto (fun n => n - 2 * m n) atTop atTop := by
  refine ⟨joint_limit_multimodule_selection m lam hm hlam, hgrowth, ?_⟩
  apply tendsto_atTop.2
  intro k
  filter_upwards [hm, eventually_ge_atTop (3*k)] with n hn hk
  omega

theorem joint_limit_linear_modules (lam : ℕ → ℝ)
    (hlam : ∀ᶠ n in atTop,
      modularThreshold n (n / 6) + modularGap n ≤ lam n ∧ lam n ≤ 1) :
    Tendsto (fun n => worldPosterior (uniformPrior n)
      (fun w => multiBitSuccess (tournamentEdge w) (deltaZero _) (n / 6) (lam n))
      (fun w => ModularTournament (tournamentEdge w) (n / 6)) (3 * n^6)) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => n / 6) atTop atTop ∧
      Tendsto (fun n : ℕ => n - 2 * (n / 6)) atTop atTop := by
  refine joint_limit_modules_and_depth_diverge _ lam ?_ hlam
    (scaling_modules_and_depth (c := 1) (by norm_num)).1
  filter_upwards [eventually_ge_atTop (6 : ℕ)] with n hn
  omega

theorem joint_limit_power_modules {c : ℝ} (hc : 0 < c) (lam : ℕ → ℝ)
    (hlam : ∀ᶠ n in atTop,
      modularThreshold n (powerModuleCount c n) + modularGap n ≤ lam n ∧ lam n ≤ 1) :
    Tendsto (fun n => worldPosterior (uniformPrior n)
      (fun w => multiBitSuccess (tournamentEdge w) (deltaZero _) (powerModuleCount c n) (lam n))
      (fun w => ModularTournament (tournamentEdge w) (powerModuleCount c n))
      (3 * n^6)) atTop (nhds 1) ∧ Tendsto (powerModuleCount c) atTop atTop ∧
      Tendsto (fun n => n - 2 * powerModuleCount c n) atTop atTop := by
  have hg := (scaling_modules_and_depth hc).2.2.1
  apply joint_limit_modules_and_depth_diverge _ lam _ hlam hg
  filter_upwards [tendsto_atTop.1 hg 1] with n hn
  have hcap : powerModuleCount c n ≤ n / 3 := min_le_left _ _
  omega

noncomputable def linearGradedWeights (n : ℕ) (k : Fin (n / 3)) : ℝ :=
  if k.val < n / 6 then 2 * triangleOddProbability (Fin n)
  else triangleOddProbability (Fin n) / 2

private noncomputable def remainingPenalty {M : ℕ} (lam : Fin M → ℝ) (r : ℕ) : ℝ :=
  ∏ k, if r ≤ k.val then 1 - lam k else 1

private theorem remainingPenalty_step {M r : ℕ} (lam : Fin M → ℝ) (hr : r < M) :
    remainingPenalty lam r = (1 - lam ⟨r, hr⟩) * remainingPenalty lam (r+1) := by
  let i : Fin M := ⟨r, hr⟩
  let f (k : Fin M) := if r ≤ k.val then 1 - lam k else 1
  let g (k : Fin M) := if r+1 ≤ k.val then 1 - lam k else 1
  have he : (∏ k ∈ Finset.univ.erase i, f k) = ∏ k ∈ Finset.univ.erase i, g k := by
    apply Finset.prod_congr rfl
    intro k hk
    have hne : k.val ≠ r := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
    simp [f, g, show r ≤ k.val ↔ r+1 ≤ k.val by omega]
  change (∏ k, f k) = (1 - lam i) * ∏ k, g k
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ g (Finset.mem_univ i), he]
  simp [f, g, i]

private theorem graded_ratio_uniform {n : ℕ} (hn : 6 ≤ n) [Nonempty (Fin n)]
    {E : Fin n → Fin n → Prop} (hE : IsTournament E) :
    let s := gradedModularScore (triangleOddProbability (Fin n)) (linearGradedWeights n) (n / 6)
    let score := gradedMemorySuccess E (deltaZero _) (linearGradedWeights n)
    let d := 1 / (4 * (n : ℝ)^3)
    0 < s ∧ 0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ score ∧
      (ModularTournament E (n / 6) → score = s) ∧
      (¬ModularTournament E (n / 6) → score ≤ s * (1-d)) := by
  intro s score d
  let p := triangleOddProbability (Fin n)
  let m := n / 6
  let M := n / 3
  let lam := linearGradedWeights n
  let S (r : ℕ) := (1-p)^r * remainingPenalty lam r
  have hs : s = S m := rfl
  have hd : d = p/2 := by
    dsimp [d, p, triangleOddProbability]
    rw [Fintype.card_fin]
    ring
  have hp : 0 < p := by
    dsimp [p, triangleOddProbability]
    positivity
  have hp2 : 2*p < 1 := by
    have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) h 3
    dsimp [p, triangleOddProbability]
    rw [Fintype.card_fin]
    rw [show 2 * (1 / (2 * (n : ℝ)^3)) = 1 / (n : ℝ)^3 by ring]
    rw [div_lt_one (by positivity)]
    linarith
  have hp1 : 0 < 1-p := by linarith
  have hlam (k : Fin M) : 0 ≤ lam k ∧ lam k < 1 := by
    unfold lam linearGradedWeights
    split_ifs <;> constructor <;> dsimp [p] at hp hp2 <;> linarith
  have hpen (r : ℕ) : 0 < remainingPenalty lam r := by
    apply Finset.prod_pos
    intro k _
    split_ifs <;> linarith [(hlam k).2]
  have hS (r : ℕ) : 0 < S r := mul_pos (pow_pos hp1 _) (hpen _)
  have hstep {r : ℕ} (hr : r < M) :
      S r * (1-p) = S (r+1) * (1-lam ⟨r,hr⟩) := by
    unfold S
    conv_lhs => rw [remainingPenalty_step lam hr]
    rw [pow_succ]
    ring
  have hbelow {r : ℕ} (hr : r < m) : S r ≤ S (r+1) * (1-d) := by
    have h := hstep (show r < M by dsimp [m,M] at *; omega)
    rw [show lam ⟨r, by dsimp [m,M] at *; omega⟩ = 2*p by
      simp [lam, linearGradedWeights, p, m] at hr ⊢; simp [hr]] at h
    have hcoeff : 1-2*p ≤ (1-d)*(1-p) := by rw [hd]; nlinarith [sq_nonneg p]
    apply (le_of_mul_le_mul_right ?_ hp1)
    calc
      _ = S (r+1) * (1-2*p) := h
      _ ≤ S (r+1) * (1-d) * (1-p) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcoeff (hS (r+1)).le
  have habove {r : ℕ} (hm : m ≤ r) (hr : r < M) : S (r+1) ≤ S r * (1-d) := by
    have h := hstep hr
    rw [show lam ⟨r, hr⟩ = p/2 by
      simp [lam, linearGradedWeights, p, m, Nat.not_lt.mpr hm]] at h
    have hcoeff : 1-p ≤ (1-d)*(1-p/2) := by rw [hd]; nlinarith [sq_nonneg p]
    apply (le_of_mul_le_mul_right ?_ (show 0 < 1-p/2 by linarith))
    calc
      _ = S r * (1-p) := h.symm
      _ ≤ S r * (1-d) * (1-p/2) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcoeff (hS r).le
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) : S a ≤ S b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      exact (ih (by omega)).trans ((hbelow (by omega)).trans
        (mul_le_of_le_one_right (hS _).le (by linarith)))
  have hanti {a b : ℕ} (ha : m ≤ a) (hab : a ≤ b) (hb : b ≤ M) : S b ≤ S a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      exact ((habove (ha.trans hab) (by omega)).trans
        (mul_le_of_le_one_right (hS _).le (by linarith))).trans (ih (by omega))
  have hcap_bound (r : ℕ) (hr : r ≤ M) (hne : r ≠ m) : S r ≤ S m * (1-d) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hbelow h).trans (mul_le_mul_of_nonneg_right
        (hmono (Nat.succ_le_of_lt h) le_rfl) (sub_nonneg.mpr hd1))
    · exact (hanti (by omega) (show m+1 ≤ r by omega) hr).trans
        (habove le_rfl (h.trans_le hr))
  have hzero : HasMultiBitMemory E 0 := by
    let x (_ : Fin n) : Bool := false
    exact ⟨fun _ _ => false, fun _ _ _ _ => rfl, ⟨⟨fun _ => ⟨x, fun _ => rfl⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩
  let r := Nat.findGreatest (HasMultiBitMemory E) M
  have hr : r ≤ M := Nat.findGreatest_le _
  have hmem : HasMultiBitMemory E r := Nat.findGreatest_spec (Nat.zero_le M) hzero
  have hcap (k : Fin M) : HasMultiBitMemory E (k.val+1) ↔ k.val+1 ≤ r :=
    ⟨Nat.le_findGreatest k.isLt, fun h => hasMultiBitMemory_mono h hmem⟩
  have hscore : score = operationalSuccess E (deltaZero _) * remainingPenalty lam r := by
    unfold score gradedMemorySuccess remainingPenalty
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    rw [if_congr (hcap k) rfl rfl]
    by_cases hk : r ≤ k.val
    · simp [hk, show ¬ k.val+1 ≤ r by omega, lam]
    · simp [hk, show k.val+1 ≤ r by omega, lam]
  have hr_mod {j : ℕ} (hj : j ≤ M) (hmod : ModularTournament E j) : r = j := by
    apply le_antisymm
    · simpa [hmod.2.1] using multibit_memory_le_card_directedTriangles hE hmem
    · exact Nat.le_findGreatest hj (modularTournament_has_multibit_memory hmod)
  have hbound (hno : ¬ModularTournament E r) (hr0 : 1 ≤ r) :
      operationalSuccess E (deltaZero _) ≤ (1-p)^r - modularGap n := by
    have hmin := min_triangles_rigidity hE
      (fun S hS => multibit_memory_requires_fvs hmem hS)
    have hne : (directedTriangles E).card ≠ r := fun h => hno (hmin.2.mp h)
    have ht : r + 1 ≤ (directedTriangles E).card := by have := hmin.1; omega
    obtain ⟨h₁,h₂,_⟩ := excess_triangles_zero_budget_gap hE (deltaZero _)
      (delta_budget_nonneg n) (deltaZero_sum _) (deltaZero_zero _) hr0
      (by rw [Fintype.card_fin]; dsimp [M] at hr; omega) ht
    rw [Fintype.card_fin] at h₂
    change operationalSuccess E (deltaZero _) ≤ (1-p)^r - _
    linarith [show modularGap n = (53 / 108 : ℝ) / (n : ℝ)^3 from rfl]
  have hop : operationalSuccess E (deltaZero _) ≤ (1-p)^r := by
    by_cases h0 : r = 0
    · rw [h0, pow_zero]
      exact operationalSuccess_le_one E _ (delta_budget_nonneg n) (deltaZero_sum _)
    by_cases hmod : ModularTournament E r
    · exact (modularTournament_zero_budget_success hmod _ (delta_budget_nonneg n)
        (deltaZero_sum _) (deltaZero_zero _)).le
    · exact (hbound hmod (by omega)).trans (sub_le_self _ (modularGap_pos (by omega)).le)
  refine ⟨hs.symm ▸ hS m, hd0, hd1, ?_, ?_, ?_⟩
  · rw [hscore]
    exact mul_nonneg (operationalSuccess_nonneg E _ (delta_budget_nonneg n)) (hpen _).le
  · intro hmod
    have hmM : m ≤ M := by dsimp [m,M]; omega
    rw [hscore, hr_mod hmM hmod, hs,
      modularTournament_zero_budget_success hmod _ (delta_budget_nonneg n)
        (deltaZero_sum _) (deltaZero_zero _)]
  · intro hno
    rw [hscore, hs]
    by_cases he : r = m
    · have hm1 : 1 ≤ r := by rw [he]; dsimp [m]; omega
      have hg := hbound (he.symm ▸ hno) hm1
      rw [he] at hg ⊢
      have hgd : d ≤ modularGap n := by
        unfold d modularGap
        rw [show 1 / (4 * (n : ℝ)^3) = (1/4 : ℝ) / (n : ℝ)^3 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hpow : (1-p)^m ≤ 1 := pow_le_one₀ hp1.le (by linarith)
      have hh : operationalSuccess E (deltaZero _) ≤ (1-p)^m * (1-d) := by
        nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hpow)]
      unfold S
      convert mul_le_mul_of_nonneg_right hh (hpen m).le using 1; ring
    · exact (mul_le_mul_of_nonneg_right hop (hpen _).le).trans (hcap_bound r hr he)

theorem graded_linear_loser_ratio {n : ℕ} [Nonempty (Fin n)] (hn : 6 ≤ n)
    {E : Fin n → Fin n → Prop} (hE : IsTournament E)
    (hbad : ¬ ModularTournament E (n / 6)) :
    gradedMemorySuccess E (deltaZero _) (linearGradedWeights n) /
      gradedModularScore (triangleOddProbability (Fin n)) (linearGradedWeights n) (n / 6)
      ≤ 1 - 1 / (4 * (n : ℝ)^3) := by
  have h := graded_ratio_uniform hn hE
  exact (div_le_iff₀ h.1).mpr (by simpa only [mul_comm] using h.2.2.2.2.2 hbad)

theorem joint_limit_graded_selection :
    Tendsto (fun n => worldPosterior (uniformPrior n)
      (fun w => gradedMemorySuccess (tournamentEdge w) (deltaZero _) (linearGradedWeights n))
      (fun w => ModularTournament (tournamentEdge w) (n / 6)) (4 * n^6)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => n / 6) atTop atTop ∧
      Tendsto (fun n : ℕ => n - 2 * (n / 6)) atTop atTop := by
  have hg := scaling_modules_and_depth (c := 1) (by norm_num)
  refine ⟨?_, hg.1, hg.2.1⟩
  apply posterior_limit_of_deficit
  filter_upwards [eventually_ge_atTop (6 : ℕ)] with n hn
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let d : ℝ := 1 / (4 * (n : ℝ)^3)
  let score (w : TournamentWorld n) :=
    gradedMemorySuccess (tournamentEdge w) (deltaZero _) (linearGradedWeights n)
  let good (w : TournamentWorld n) := ModularTournament (tournamentEdge w) (n / 6)
  let s := gradedModularScore (triangleOddProbability (Fin n)) (linearGradedWeights n) (n / 6)
  let N := 4 * n^6
  have h (w : TournamentWorld n) := graded_ratio_uniform hn w.property
  obtain ⟨hs,hd,hd1,_⟩ := h (Classical.choice (inferInstance : Nonempty (TournamentWorld n)))
  obtain ⟨hG,hodds⟩ := uniform_loser_odds (uniform_modular_support (show 3 * (n / 6) ≤ n by omega))
  have hp := worldPosterior_robust_deficit _ score good (uniform_nonneg n)
    (fun w => (h w).2.2.2.1) hG s (s*(1-d)) hs
    (fun w hw => ((h w).2.2.2.2.1 hw).ge) (fun w hw => (h w).2.2.2.2.2 hw) N
  rw [mul_div_cancel_left₀ _ hs.ne'] at hp
  refine ⟨hp.1, hp.2.trans ((mul_le_mul_of_nonneg_right hodds
    (pow_nonneg (sub_nonneg.mpr hd1) _)).trans ((geometric_envelope n N hd1).trans
      (Real.exp_le_exp.mpr ?_)))⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcost : (N : ℝ) * d = (n : ℝ)^3 := by
    dsimp [N,d]
    push_cast
    field_simp; ring
  rw [hcost]
  exact (sub_le_sub_right (entropy_bound n) _).trans (cubic_dominates n hn)

theorem fixed_memory_margin_eventually (m : ℕ → ℕ) {lam : ℝ} (hl : 0 < lam)
    (hm : ∀ᶠ n in atTop, 3 * m n ≤ n) :
    ∀ᶠ n in atTop, modularThreshold n (m n) + modularGap n ≤ lam := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / lam)
  filter_upwards [hm, eventually_ge_atTop (max 1 k)] with n hn hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hkn : 1 / lam < (n : ℝ) := hk.trans_le
    (by exact_mod_cast (show k ≤ n by omega))
  have hlam_n : 1 / (n : ℝ) ≤ lam := by
    apply (div_le_iff₀ hn0).mpr
    linarith [(div_lt_iff₀ hl).mp hkn]
  let p : ℝ := 1 / (2*(n : ℝ)^3)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hc := pow_le_pow_right₀ hn1 (by decide : 2 ≤ 3)
  have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hn1 (by decide : 1 ≤ 2)
  have hp1 : p ≤ 1 := by
    unfold p
    apply (div_le_one (by positivity)).2
    linarith
  have hbern : modularThreshold n (m n) ≤ (m n : ℝ) * p := by
    have hb := one_add_mul_le_pow (a := -p) (by linarith : (-2 : ℝ) ≤ -p) (m n)
    change 1 - (1-p)^(m n) ≤ _
    rw [← sub_eq_add_neg, mul_neg] at hb
    linarith
  have hm' : (m n : ℝ) ≤ n := by exact_mod_cast (show m n ≤ n by omega)
  calc
    _ ≤ (m n : ℝ) * p + modularGap n := add_le_add_right hbern _
    _ ≤ (n : ℝ) * p + modularGap n := add_le_add_right (mul_le_mul_of_nonneg_right hm' hp) _
    _ = ((n : ℝ)/2 + 53/108) / (n : ℝ)^3 := by
      unfold p modularGap
      ring
    _ ≤ (n : ℝ)^2 / (n : ℝ)^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _ = 1 / (n : ℝ) := by field_simp; ring
    _ ≤ lam := hlam_n

/-! ## Nested edge filtrations -/

theorem flat_condensation_forbids_second_layer {V : Type*} [Finite V]
    (E : V → V → Prop) :
    DAG (CondensationLt E) ∧ ¬ HasBistableMemory (CondensationLt E) :=
  ⟨condensation_acyclic E, dag_no_bistable_memory (condensation_acyclic E)⟩

structure StratifiedWorld (V : Type*) (L : ℕ) where
  layer : Fin L → V → V → Prop
  monotone : ∀ ⦃i j : Fin L⦄, i ≤ j → ∀ u v, layer i u v → layer j u v

def scaleSCC {V : Type*} {L : ℕ} (W : StratifiedWorld V L) (i : Fin L) :=
  SameSCC (W.layer i)

theorem stratified_scc_coarsens {V : Type*} {L : ℕ} (W : StratifiedWorld V L)
    {i j : Fin L} (hij : i ≤ j) {u v : V} (h : scaleSCC W i u v) :
    scaleSCC W j u v :=
  ⟨h.1.mono (W.monotone hij), h.2.mono (W.monotone hij)⟩

/-- The quotient at a larger threshold sees all inter-block edges present at
that threshold. Edges within old blocks are discarded. -/
def inducedCoarseEdge {V : Type*} (E F : V → V → Prop) (a b : SCCQuotient E) : Prop :=
  ∃ u v, Quotient.mk _ u = a ∧ Quotient.mk _ v = b ∧ F u v ∧ a ≠ b

def CoarseVertex {V : Type*} {L : ℕ} (W : StratifiedWorld V L) : Fin L → Type _
  | ⟨0, _⟩ => V
  | ⟨k+1, h⟩ => SCCQuotient (W.layer ⟨k, by omega⟩)

noncomputable instance {V : Type*} [Fintype V] {L : ℕ} (W : StratifiedWorld V L) :
    (i : Fin L) → Fintype (CoarseVertex W i)
  | ⟨0, _⟩ => ‹Fintype V›
  | ⟨k+1, h⟩ => sccQuotientFintype (W.layer ⟨k, by omega⟩)

noncomputable instance {V : Type*} [DecidableEq V] {L : ℕ} (W : StratifiedWorld V L) :
    (i : Fin L) → DecidableEq (CoarseVertex W i)
  | ⟨0, _⟩ => ‹DecidableEq V›
  | ⟨_+1, _⟩ => Classical.decEq _

def CoarseGraph {V : Type*} {L : ℕ} (W : StratifiedWorld V L) :
    (i : Fin L) → CoarseVertex W i → CoarseVertex W i → Prop
  | ⟨0, h⟩ => W.layer ⟨0, h⟩
  | ⟨k+1, h⟩ => inducedCoarseEdge (W.layer ⟨k, by omega⟩) (W.layer ⟨k+1, h⟩)

theorem coarse_reaches_iff_layer_reaches {V : Type*} {E F : V → V → Prop}
    (hEF : ∀ u v, E u v → F u v) (u v : V) :
    Reaches (inducedCoarseEdge E F) (Quotient.mk _ u) (Quotient.mk _ v) ↔ Reaches F u v := by
  have transport {a b : V} (h : Quotient.mk (sccSetoid E) a = Quotient.mk _ b) :
      Reaches F a b := ((Quotient.exact h : SameSCC E a b).1).mono hEF
  constructor
  · generalize he : Quotient.mk (sccSetoid E) v = b
    intro h
    induction h generalizing v with
    | refl => exact transport he.symm
    | @tail a b _ hab ih =>
      obtain ⟨x,y,hx,hy,hxy,_⟩ := hab
      exact (ih x hx).trans ((Relation.ReflTransGen.single hxy).trans (transport (hy.trans he.symm)))
  · intro h
    induction h with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      by_cases he : Quotient.mk (sccSetoid E) a = Quotient.mk _ b
      · exact he ▸ ih
      · exact ih.tail ⟨a,b,rfl,rfl,hab,he⟩

theorem coarse_scc_matches_next_scale {V : Type*} {L : ℕ} (W : StratifiedWorld V L)
    {i j : Fin L} (hij : i ≤ j) (u v : V) :
    SameSCC (inducedCoarseEdge (W.layer i) (W.layer j)) (Quotient.mk _ u) (Quotient.mk _ v)
      ↔ scaleSCC W j u v :=
  and_congr (coarse_reaches_iff_layer_reaches (W.monotone hij) u v)
    (coarse_reaches_iff_layer_reaches (W.monotone hij) v u)

theorem monotone_tournament_quotient_is_condensation {V : Type*} {E F : V → V → Prop}
    (hE : IsTournament E) (hEF : ∀ u v, E u v → F u v)
    (hC : IsTournament (inducedCoarseEdge E F)) :
    inducedCoarseEdge E F = CondensationLt E := by
  have hinc (a b : SCCQuotient E) (hab : CondensationLt E a b) : inducedCoarseEdge E F a b := by
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective b
    have hne : u ≠ v := fun h => hab.2 (congrArg (Quotient.mk _) h)
    rcases hE.2.2 u v hne with h | h
    · exact ⟨u,v,rfl,rfl,hEF _ _ h,hab.2⟩
    · exact (hab.2 (Quotient.sound ⟨hab.1, Relation.ReflTransGen.single h⟩)).elim
  funext a b
  apply propext
  refine ⟨fun hab => ?_, hinc a b⟩
  rcases tournament_condensation_trichotomy hE a b with he | he | he
  · exact (hC.1 a (he ▸ hab)).elim
  · exact he
  · exact (hC.2.1 a b hab (hinc b a he)).elim

def CrystallizedStratifiedWorld {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (W : StratifiedWorld V L) : Prop :=
  ∀ i : Fin L, ModularTournament (CoarseGraph W i) (3 ^ (L - 1 - i.val))

private theorem crystallized_layer_zero {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (W : StratifiedWorld V L) (hW : CrystallizedStratifiedWorld W) (h : 0 < L) :
    ModularTournament (W.layer ⟨0,h⟩) (3 ^ (L-1)) := by
  simpa [CoarseGraph, CoarseVertex] using hW ⟨0,h⟩

theorem crystallized_stratified_impossible {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (hL : 2 ≤ L) (W : StratifiedWorld V L) : ¬ CrystallizedStratifiedWorld W := by
  classical
  intro hW
  let i : Fin L := ⟨0, by omega⟩
  let j : Fin L := ⟨1, by omega⟩
  have hE : IsTournament (W.layer i) := (crystallized_layer_zero W hW (by omega)).1
  letI : DecidableEq (SCCQuotient (W.layer i)) := Classical.decEq _
  have hmod : ModularTournament (inducedCoarseEdge (W.layer i) (W.layer j)) (3 ^ (L-1-1)) :=
    hW j
  have he := monotone_tournament_quotient_is_condensation hE
    (W.monotone (show i ≤ j by change (0 : ℕ) ≤ 1; decide)) hmod.1
  rw [he] at hmod
  have hempty := (tournament_dag_iff_no_triangles hmod.1).mp (condensation_acyclic (W.layer i))
  have hz := hmod.2.1
  rw [hempty, Finset.card_empty] at hz
  exact (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)) hz.symm

theorem crystallized_stratified_scc_sizes {L : ℕ} (W : StratifiedWorld (Fin (3^L)) L)
    (hW : CrystallizedStratifiedWorld W) (i : Fin L) :
    Fintype.card (SCCQuotient (W.layer i)) = 3^(L-1-i.val) ∧
    ∀ v, (sccVertices (W.layer i) v).card = 3^(i.val+1) := by
  have hL : L = 1 := by
    have hi := i.isLt
    by_contra hn
    exact crystallized_stratified_impossible (by omega) W hW
  subst L
  have hi : i = ⟨0, by decide⟩ := Subsingleton.elim _ _
  subst i
  have hmod := crystallized_layer_zero W hW (by decide)
  exact ⟨by simpa using (modularTournament_scc_depth hmod).2,
    fun v => by simpa using modularTournament_all_triples hmod (by simp) v⟩

theorem crystallized_stratified_exists (L : ℕ) :
    (∃ W : StratifiedWorld (Fin (3^L)) L, CrystallizedStratifiedWorld W) ↔ L ≤ 1 := by
  constructor
  · rintro ⟨W,hW⟩
    by_contra h
    exact crystallized_stratified_impossible (by omega) W hW
  · intro hL
    obtain rfl | h := Nat.eq_zero_or_pos L
    · exact ⟨⟨Fin.elim0, fun {i} => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
    have he : L = 1 := by omega
    subst L
    let W : StratifiedWorld (Fin (3^1)) 1 :=
      ⟨fun _ => modularTournamentEdge 1, fun {_ _} _ _ _ h => h⟩
    refine ⟨W, fun i => ?_⟩
    have hi : i = ⟨0, by decide⟩ := Subsingleton.elim _ _
    subst i
    exact modularTournament_exists 3 1 (by decide)

theorem crystallized_stratified_top {L : ℕ} (W : StratifiedWorld (Fin (3^L)) L)
    (hW : CrystallizedStratifiedWorld W) (hL : 0 < L) :
    Fintype.card (SCCQuotient (W.layer ⟨L-1, by omega⟩)) = 1 := by
  simpa using (crystallized_stratified_scc_sizes W hW ⟨L-1, by omega⟩).1

instance {V : Type*} [Nonempty V] {L : ℕ} (W : StratifiedWorld V L) :
    (i : Fin L) → Nonempty (CoarseVertex W i)
  | ⟨0, _⟩ => ‹Nonempty V›
  | ⟨k+1, h⟩ => ‹Nonempty V›.map (Quotient.mk (sccSetoid (W.layer ⟨k, by omega⟩)))

noncomputable def stratifiedEpisodeScore {L : ℕ} (W : StratifiedWorld (Fin (3^L)) L)
    (lam : Fin L → ℝ) : ℝ :=
  ∏ i : Fin L, multiBitSuccess (CoarseGraph W i) (deltaZero _) (3^(L-1-i.val)) (lam i)

/-- A positive prior on the all-modular class forces one layer when the
world has at least one scale. On that layer strict and noisy selection hold. -/
theorem stratified_multilayer_crystallization_selection {Ω : Type*} [Fintype Ω] {L : ℕ}
    (hL : 0 < L) (world : Ω → StratifiedWorld (Fin (3^L)) L)
    (hT : ∀ w i, IsTournament (CoarseGraph (world w) i))
    (μ : Ω → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hG : 0 < priorMass μ (fun w => CrystallizedStratifiedWorld (world w)))
    (lam : Fin L → ℝ)
    (hl : ∀ i, modularThreshold (3^(L-i.val)) (3^(L-1-i.val)) < lam i ∧ lam i ≤ 1) :
    L = 1 ∧ ∃ s : ℝ, 0 < s ∧
      (∀ w, CrystallizedStratifiedWorld (world w) → stratifiedEpisodeScore (world w) lam = s) ∧
      (∀ w, ¬ CrystallizedStratifiedWorld (world w) → stratifiedEpisodeScore (world w) lam < s) ∧
      SelectedPhase μ (fun w => stratifiedEpisodeScore (world w) lam)
        (fun w => CrystallizedStratifiedWorld (world w)) s := by
  have he : L = 1 := by
    by_contra h
    have hnone (w : Ω) : ¬ CrystallizedStratifiedWorld (world w) :=
      crystallized_stratified_impossible (by omega) _
    simp [priorMass, hnone] at hG
  subst L
  let i : Fin 1 := ⟨0, by decide⟩
  let good (w : Ω) := CrystallizedStratifiedWorld (world w)
  let score (w : Ω) := stratifiedEpisodeScore (world w) lam
  let s : ℝ := 1-triangleOddProbability (Fin 3)
  have hmod (w : Ω) : good w ↔ ModularTournament ((world w).layer i) 1 :=
    ⟨fun h => h i, fun h j => (Subsingleton.elim i j) ▸ h⟩
  have hscore (w : Ω) : score w = multiBitSuccess ((world w).layer i) (deltaZero _) 1 (lam i) := by
    unfold score stratifiedEpisodeScore
    rw [Fin.prod_univ_one]
    rfl
  have hgap : 0 < min (lam i - modularThreshold 3 1) (modularGap 3) :=
    lt_min (sub_pos.mpr (hl i).1) (modularGap_pos (by decide))
  have h (w : Ω) := multibit_gap (hT w i : IsTournament ((world w).layer i))
    (show 1 ≤ 1 by decide) (by decide : 3 * 1 ≤ Fintype.card (Fin 3))
    (deltaZero _) (deltaZero_nonneg _) (deltaZero_sum _) (deltaZero_zero _)
    (by simpa using hgap) (hl i).2
  have hs : 0 < s := by norm_num [s, triangleOddProbability]
  have hs1 : s ≤ 1 := by norm_num [s, triangleOddProbability]
  have hp (w : Ω) : 0 ≤ score w := by rw [hscore]; exact (h w).2.2.2.2.1
  have hwinner (w : Ω) (hw : good w) : score w = s := by
    rw [hscore]
    simpa [s] using (h w).2.2.2.2.2.1 ((hmod w).mp hw)
  have hloser (w : Ω) (hw : ¬ good w) : score w < s := by
    rw [hscore]
    have hb := (h w).2.2.2.2.2.2 (fun h => hw ((hmod w).mpr h))
    have hb' : multiBitSuccess ((world w).layer i) (deltaZero _) 1 (lam i) ≤
        s - min (lam i - modularThreshold 3 1) (modularGap 3) := by
      simpa [s] using hb
    linarith
  obtain ⟨hlim,r,hr,hrs,hbound,hdef⟩ :=
    finite_strict_class_selection μ score good hμ hp hG s hs hwinner hloser
  exact ⟨rfl, s, hs, hwinner, hloser, ⟨hlim, r, hr, hrs, hbound, hdef, fun η hη hcut =>
    noisy_strict_class_selection μ score good hμ hp hG s η hs hs1 hη hwinner
      (fun w hw => ⟨hloser w hw, hcut.trans_le (sub_le_sub_left (hbound w hw) _)⟩)⟩⟩

private theorem noisy_positive {s η : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hη : 0 ≤ η) (N : ℕ) : 0 < noisyLikelihood s η N := by
  rw [noisyLikelihood_eq_binomial_sum]
  have hzero : (0 : ℝ) ≤ η * N := by positivity
  refine (pow_pos hs N).trans_le ?_
  calc
    _ = (if (↑(0 : ℕ) : ℝ) ≤ η * N then
      (N.choose 0 : ℝ) * ((1-s)^0 * s^(N-0)) else 0) := by simp [hzero]
    _ ≤ _ := by
      refine Finset.single_le_sum (f := fun (k : ℕ) => if (k : ℝ) ≤ η * N then
        (N.choose k : ℝ) * ((1-s)^k * s^(N-k)) else 0) ?_ (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      intro k _
      dsimp only
      split_ifs
      · exact mul_nonneg (by positivity)
          (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs1) _) (pow_nonneg hs.le _))
      · rfl

/-- With a tolerance below half the winner's failure rate, the binomial mass
ratio has a linear exponent in the success gap. -/
private theorem noisy_ratio_envelope {t s η : ℝ} (ht : 0 ≤ t) (hts : t < s)
    (hs1 : s < 1) (hηs : η ≤ (1-s)/2) (N : ℕ) :
    noisyLikelihood t η N ≤ noisyLikelihood s η N * Real.exp (-(s-t)/2 * N) := by
  have hs := ht.trans_lt hts
  rcases eq_or_lt_of_le ht with rfl | ht0
  · cases N with
    | zero => simp [noisyLikelihood_eq_binomial_sum]
    | succ N =>
      have hz : noisyLikelihood 0 η (N+1) = 0 := by
        rw [noisyLikelihood_eq_binomial_sum]
        apply Finset.sum_eq_zero
        intro k _
        split_ifs with hk
        · have hN : (0 : ℝ) < (↑(N+1) : ℝ) := by positivity
          have hη1 : η < 1 := by linarith
          have hlt := hk.trans_lt (mul_lt_of_lt_one_left hN hη1)
          have hk' : k < N+1 := by exact_mod_cast hlt
          simp [Nat.sub_ne_zero_of_lt hk']
        · rfl
      rw [hz]
      exact mul_nonneg (noisyLikelihood_nonneg hs.le hs1.le _) (Real.exp_pos _).le
  let a := 1-s
  let d := s-t
  let u := (1-t)/a
  let v := t/s
  have ha : 0 < a := sub_pos.mpr hs1
  have hd : 0 < d := sub_pos.mpr hts
  have hu : 0 < u := div_pos (sub_pos.mpr (hts.trans hs1)) ha
  have hv : 0 < v := div_pos ht0 hs
  have hlogu : Real.log u ≤ d/a := by
    refine (Real.log_le_sub_one_of_pos hu).trans_eq ?_
    dsimp [u,d]
    rw [div_sub_one ha.ne']
    congr 1
    dsimp [a]
    ring
  have hlogv : Real.log v ≤ -(d/s) := by
    refine (Real.log_le_sub_one_of_pos hv).trans_eq ?_
    dsimp [v,d]
    rw [div_sub_one hs.ne', ← neg_div]
    ring
  have hterm (k : ℕ) (hk : k ≤ N) (hkη : (k : ℝ) ≤ η*N) :
      (1-t)^k * t^(N-k) ≤ (a^k * s^(N-k)) * Real.exp (-d/2 * N) := by
    have hcoef : 0 ≤ d/a + d/s := by positivity
    have hk' := hkη.trans (mul_le_mul_of_nonneg_right hηs (by positivity : 0 ≤ (N : ℝ)))
    have hh := mul_le_mul_of_nonneg_right hk' hcoef
    have hidentity : a/2 * (d/a+d/s) - d/s = -d/(2*s) := by
      dsimp [a] at ha ⊢
      field_simp; ring
    have hlast : -d/(2*s) ≤ -d/2 := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)
    have hlog : (k : ℝ)*Real.log u + ((N-k : ℕ) : ℝ)*Real.log v ≤ -d/2 * N := by
      calc
        _ ≤ (k : ℝ)*(d/a) + ((N-k : ℕ) : ℝ)*(-(d/s)) :=
          add_le_add (mul_le_mul_of_nonneg_left hlogu (by positivity))
            (mul_le_mul_of_nonneg_left hlogv (by positivity))
        _ = (k : ℝ)*(d/a+d/s) - (N : ℝ)*(d/s) := by rw [Nat.cast_sub hk]; ring
        _ ≤ (a/2 * (d/a+d/s) - d/s) * N := by dsimp [a] at hh ⊢; linarith
        _ ≤ _ := by rw [hidentity]; exact mul_le_mul_of_nonneg_right hlast (by positivity)
    have hpow : u^k * v^(N-k) ≤ Real.exp (-d/2 * N) := by
      simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log hu, Real.exp_log hv] using
        Real.exp_le_exp.mpr hlog
    calc
      _ = (a*u)^k * (s*v)^(N-k) := by
        rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hs.ne']
      _ = (a^k * s^(N-k)) * (u^k * v^(N-k)) := by simp only [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [noisyLikelihood_eq_binomial_sum, noisyLikelihood_eq_binomial_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  by_cases h : (k : ℝ) ≤ η*N
  · simp only [if_pos h, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [mul_assoc] using hterm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) h
  · simp [h]

theorem joint_limit_noisy_multimodule (m : ℕ → ℕ) (lam : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n ∧ 3 * m n ≤ n)
    (hlam : ∀ᶠ n in atTop, modularThreshold n (m n) + modularGap n ≤ lam n ∧ lam n ≤ 1) :
    Tendsto (fun n => noisyPosterior (uniformPrior n)
      (fun w => multiBitSuccess (tournamentEdge w) (deltaZero _) (m n) (lam n))
      (fun w => ModularTournament (tournamentEdge w) (m n))
      (modularGap n / 2) (12 * n^9)) atTop (nhds 1) := by
  apply posterior_limit_of_deficit
  filter_upwards [hm, hlam, eventually_ge_atTop (6 : ℕ)] with n hm hl hn
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let p := triangleOddProbability (Fin n)
  let s := (1-p)^(m n)
  let d := modularGap n
  let η := d/2
  let N := 12*n^9
  let score (w : TournamentWorld n) :=
    multiBitSuccess (tournamentEdge w) (deltaZero _) (m n) (lam n)
  let good (w : TournamentWorld n) := ModularTournament (tournamentEdge w) (m n)
  have hd : 0 < d := modularGap_pos (by omega)
  have he := modular_gap_eq hl.1
  have hgap : 0 < min (lam n - modularThreshold n (m n)) (modularGap n) := he.symm ▸ hd
  have h (w : TournamentWorld n) := multibit_gap w.property hm.1
    (by simpa using hm.2) (deltaZero _) (delta_budget_nonneg n) (deltaZero_sum _)
    (deltaZero_zero _) (by simpa using hgap) hl.2
  obtain ⟨hs,hs1,_,_,_⟩ := h (Classical.choice (inferInstance : Nonempty (TournamentWorld n)))
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hdp : d ≤ p := by
    dsimp [d, modularGap, p, triangleOddProbability]
    rw [Fintype.card_fin, show 1 / (2 * (n : ℝ)^3) = (1/2 : ℝ) / (n : ℝ)^3 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hsp : s ≤ 1-p := by
    have hp0 : 0 ≤ p := hd.le.trans hdp
    have hp1 : 0 ≤ 1-p := by
      dsimp [p, triangleOddProbability]
      rw [Fintype.card_fin]
      have hcast : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hcast 3
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    simpa only [pow_one] using pow_le_pow_of_le_one hp1 (show 1-p ≤ 1 by linarith) hm.1
  have hηs : η ≤ (1-s)/2 := by dsimp [η]; linarith
  have hs' : s < 1 := by linarith
  let A := noisyLikelihood s η N
  let R := Real.exp (-d/2 * (N : ℝ))
  have hA : 0 < A := noisy_positive hs hs1 hη N
  have hall (w : TournamentWorld n) : 0 ≤ score w ∧ score w ≤ 1 := by
    refine ⟨(h w).2.2.2.2.1, ?_⟩
    by_cases hw : good w
    · exact ((h w).2.2.2.2.2.1 hw).le.trans hs1
    · have hb := (h w).2.2.2.2.2.2 hw
      simp only [Fintype.card_fin, he] at hb
      linarith
  obtain ⟨hG,hodds⟩ := uniform_loser_odds (uniform_modular_support hm.2)
  have hb := worldPosterior_robust_deficit (uniformPrior n)
    (fun w => noisyLikelihood (score w) η N) good (uniform_nonneg n)
    (fun w => noisyLikelihood_nonneg (hall w).1 (hall w).2 N) hG A (A*R) hA
    (fun w hw => by
      change A ≤ noisyLikelihood (score w) η N
      rw [show score w = s from (h w).2.2.2.2.2.1 hw]) (fun w hw => by
      have hbad := (h w).2.2.2.2.2.2 hw
      simp only [Fintype.card_fin, he] at hbad
      have ht : score w < s := by linarith
      refine (noisy_ratio_envelope (hall w).1 ht hs' hηs N).trans ?_
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) 1
  rw [pow_one, mul_div_cancel_left₀ _ hA.ne'] at hb
  refine ⟨hb.1, hb.2.trans ((mul_le_mul_of_nonneg_right hodds (Real.exp_pos _).le).trans ?_)⟩
  change (2 : ℝ)^(n*(n-1)/2) * Real.exp (-d/2 * (N : ℝ)) ≤ _
  have htwo : (2 : ℝ)^(n*(n-1)/2) = Real.exp ((↑(n*(n-1)/2) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [htwo, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcost : (d/2) * (N : ℝ) = (53/18 : ℝ) * (n : ℝ)^6 := by
    dsimp [d, modularGap, N]
    push_cast
    field_simp; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hc := pow_le_pow_right₀ hn1 (by decide : 3 ≤ 6)
  linarith [entropy_bound n, cubic_dominates n hn, hcost, hc,
    show 0 ≤ (35/18 : ℝ) * (n : ℝ)^6 by positivity]

end TongWorld.TemporalSelection
