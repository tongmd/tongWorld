import TongWorld.PhysicalConsequences

/-! # A constructed positive gap and exponential weighted-consensus decay -/
namespace TongWorld
open Set Filter
open scoped BigOperators Topology

noncomputable def consensusDissipation {I : Type*} [Fintype I]
    (w : I → I → ℝ) (x : I → ℝ) : ℝ := ∑ i, ∑ j, w i j*(x i-x j)^2

private theorem dissipation_nonneg {I : Type*} [Fintype I]
    (w : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j) (x : I → ℝ) :
    0 ≤ consensusDissipation w x :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)

private theorem dissipation_zero_constant {I : Type*} [Fintype I]
    (G : SimpleGraph I) (hG : G.Connected) (w : I → I → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (he : ∀ i j, G.Adj i j → 0 < w i j)
    (x : I → ℝ) (hzero : consensusDissipation w x = 0) : ∀ i j, x i = x j := by
  have hedge (i j : I) (hij : G.Adj i j) : x i = x j := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg (x i-x j)))).mp hzero i (Finset.mem_univ i)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hw i j) (sq_nonneg (x i-x j)))).mp hrow j (Finset.mem_univ j)
    have hs : (x i-x j)^2 = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (he i j hij))
    nlinarith
  intro i j
  obtain ⟨p⟩ := hG.preconnected i j
  induction p with
  | nil => rfl
  | @cons a b c hab p ih => exact (hedge a b hab).trans ih

/-- Finite connected positive couplings construct a positive Rayleigh gap on
mean-zero vectors. The gap is obtained by compact minimization on the centered
unit sphere; it is not supplied as a conclusion-shaped hypothesis. -/
theorem connected_consensus_gap {I : Type*} [Fintype I]
    (G : SimpleGraph I) (hG : G.Connected) (w : I → I → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (he : ∀ i j, G.Adj i j → 0 < w i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : I → ℝ, (∑ i, x i) = 0 →
      δ*(∑ i, (x i)^2) ≤ consensusDissipation w x := by
  classical
  letI : Nonempty I := hG.nonempty
  let S : Set (EuclideanSpace ℝ I) := Metric.sphere 0 1 ∩ {x | (∑ i, x i) = 0}
  have hc : IsCompact S := (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hQ : Continuous (fun x : EuclideanSpace ℝ I => consensusDissipation w x) := by
    unfold consensusDissipation
    fun_prop
  have hpos : ∀ x ∈ S, 0 < consensusDissipation w x := by
    intro x hx
    have hn : (∑ i, (x i)^2) = 1 := by
      have h := hx.1
      rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at h
      simpa using h
    have hz : (∑ i, x i) = 0 := hx.2
    by_contra! hle
    have hzero := le_antisymm hle (dissipation_nonneg w hw x)
    have hconst := dissipation_zero_constant G hG w hw he x hzero
    let i₀ : I := Classical.choice inferInstance
    have hc0 : x i₀ = 0 := by
      have hs : (∑ i, x i) = (Fintype.card I : ℝ)*x i₀ := by
        calc
          (∑ i, x i) = ∑ _i : I, x i₀ := Finset.sum_congr rfl (fun i _ => hconst i i₀)
          _ = _ := by simp
      rw [hs] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
    have hxzero : ∀ i, x i = 0 := fun i => (hconst i i₀).trans hc0
    simp only [hxzero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hn
    norm_num at hn
  obtain ⟨δ,hδ,hδS⟩ := hc.exists_forall_le' hQ.continuousOn hpos
  refine ⟨δ,hδ,?_⟩
  intro x hx
  let A : ℝ := ∑ i, (x i)^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  change δ*A ≤ consensusDissipation w x
  rcases eq_or_lt_of_le hA with hAz | hAp
  · rw [← hAz, mul_zero]
    exact dissipation_nonneg w hw x
  let y : EuclideanSpace ℝ I := fun i => x i / Real.sqrt A
  have hyS : y ∈ S := by
    constructor
    · rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
      change (∑ i, (x i / Real.sqrt A)^2) = 1^2
      simp_rw [div_pow, ← Finset.sum_div]
      change A/(Real.sqrt A)^2 = 1^2
      rw [Real.sq_sqrt hA, div_self hAp.ne']
      norm_num
    · change (∑ i, x i/Real.sqrt A) = 0
      rw [← Finset.sum_div, hx, zero_div]
  have hg := hδS y hyS
  have hscale : consensusDissipation w y = consensusDissipation w x / A := by
    unfold consensusDissipation
    change (∑ i, ∑ j, w i j * (x i / Real.sqrt A - x j / Real.sqrt A)^2) = _
    simp_rw [← sub_div, div_pow, Real.sq_sqrt hA, ← mul_div_assoc,
      ← Finset.sum_div]
  rw [hscale] at hg
  exact (le_div_iff₀ hAp).mp hg

private theorem weighted_energy_derivative_identity {I : Type*} [Fintype I]
    (w : I → I → ℝ) (c : I → ℝ) (hw : ∀ i j, w i j = w j i) :
    ∑ i, 2 * c i * consensusFlow w c i =
      -(∑ i, ∑ j, w i j * (c i - c j) ^ 2) := by
  let A : ℝ := ∑ i, ∑ j, c i * w i j * (c j - c i)
  have hswap : A = ∑ i, ∑ j, c j * w i j * (c i - c j) := by
    dsimp [A]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hw j i]
  have hform : (∑ i, 2 * c i * consensusFlow w c i) = 2 * A := by
    dsimp [consensusFlow, A]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hform, two_mul]
  calc
    A + A = A + ∑ i, ∑ j, c j * w i j * (c i - c j) := congrArg (A + ·) hswap
    _ = ∑ i, ∑ j, (c i * w i j * (c j - c i) +
        c j * w i j * (c i - c j)) := by
      dsimp [A]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
    _ = _ := by
      simp_rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring


noncomputable def consensusMean {I : Type*} [Fintype I] (x : I → ℝ) : ℝ :=
  (∑ i, x i)/(Fintype.card I : ℝ)

/-- Exponential consensus for every actual solution of the symmetric weighted
ODE on a finite connected graph. The positive gap is constructed from the
couplings; no exponential solution, eigenbasis, or decay estimate is assumed. -/
theorem connected_consensus_exponential_decay {I : Type*} [Fintype I]
    (G : SimpleGraph I) (hG : G.Connected) (w : I → I → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (he : ∀ i j, G.Adj i j → 0 < w i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ → I → ℝ,
      (∀ u i, HasDerivAt (fun t => c t i) (consensusFlow w (c u) i) u) →
      ∀ s t : ℝ, s ≤ t →
        (∑ i, (c t i-consensusMean (c s))^2) ≤
          Real.exp (-δ*(t-s))*(∑ i, (c s i-consensusMean (c s))^2) := by
  classical
  letI : Nonempty I := hG.nonempty
  obtain ⟨δ,hδ,hgap⟩ := connected_consensus_gap G hG w hw he
  refine ⟨δ,hδ,?_⟩
  intro c hODE s t hst
  let m := consensusMean (c s)
  let d : ℝ → I → ℝ := fun u i => c u i-m
  let E : ℝ → ℝ := fun u => ∑ i, (d u i)^2
  have hmass := (consensus_conservation_and_dissipation w c hsym hw hODE).1
  have hcenter (u : ℝ) : (∑ i, d u i) = 0 := by
    dsimp [d,m,consensusMean]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card I : ℝ) ≠ 0)]
    exact sub_eq_zero.mpr (hmass u s)
  have hflow (u : ℝ) (i : I) : consensusFlow w (d u) i = consensusFlow w (c u) i := by
    unfold consensusFlow
    apply Finset.sum_congr rfl
    intro j _
    dsimp [d]
    ring
  have hdODE (u : ℝ) (i : I) : HasDerivAt (fun t => d t i) (consensusFlow w (d u) i) u := by
    rw [hflow]
    exact (hODE u i).sub_const m
  have hE (u : ℝ) : HasDerivAt E (-consensusDissipation w (d u)) u := by
    have hi (i : I) : HasDerivAt (fun t => (d t i)^2)
        (2*d u i*consensusFlow w (d u) i) u := by simpa using (hdODE u i).pow 2
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => hi i)
    simpa only [weighted_energy_derivative_identity w (d u) hsym] using h
  have hH (u : ℝ) : HasDerivAt (fun t => Real.exp (δ*t)*E t)
      (Real.exp (δ*u)*(δ*E u-consensusDissipation w (d u))) u := by
    have h := (((hasDerivAt_id u).const_mul δ).exp).mul (hE u)
    convert h using 1
    simp only [id_eq, mul_one]
    ring
  have hmono : Antitone (fun u => Real.exp (δ*u)*E u) := by
    apply antitone_of_deriv_nonpos (fun u => (hH u).differentiableAt)
    intro u
    rw [(hH u).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    exact sub_nonpos.mpr (hgap (d u) (hcenter u))
  have hbound := hmono hst
  have hfinal : E t ≤ (Real.exp (δ*s)/Real.exp (δ*t))*E s := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (Real.exp_pos (δ*t))).mpr
    simpa only [mul_comm] using hbound
  rw [← Real.exp_sub, show δ*s-δ*t = -δ*(t-s) by ring] at hfinal
  exact hfinal

/-- Every component of an actual consensus solution converges to the conserved
initial arithmetic mean; this follows from the constructed gap, with no
convergence premise imposed on the solution. -/
theorem connected_consensus_converges {I : Type*} [Fintype I]
    (G : SimpleGraph I) (hG : G.Connected) (w : I → I → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (he : ∀ i j, G.Adj i j → 0 < w i j)
    (c : ℝ → I → ℝ)
    (hODE : ∀ u i, HasDerivAt (fun t => c t i) (consensusFlow w (c u) i) u)
    (s : ℝ) (i : I) :
    Tendsto (fun t => c t i) atTop (𝓝 (consensusMean (c s))) := by
  classical
  obtain ⟨δ,hδ,hdecay⟩ := connected_consensus_exponential_decay G hG w hsym hw he
  have ht : Tendsto (fun t : ℝ => δ*(t-s)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id).const_mul_atTop hδ
  have hexp : Tendsto (fun t : ℝ => Real.exp (-δ*(t-s))) atTop (𝓝 0) := by
    simpa only [neg_mul, Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hsq : Tendsto (fun t => (c t i-consensusMean (c s))^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (g := fun t => Real.exp (-δ*(t-s))*(∑ j, (c s j-consensusMean (c s))^2))
    · filter_upwards [eventually_ge_atTop s] with t hst
      exact (Finset.single_le_sum (fun j _ => sq_nonneg (c t j-consensusMean (c s)))
        (Finset.mem_univ i)).trans (hdecay c hODE s t hst)
    · simpa using hexp.mul_const (∑ j, (c s j-consensusMean (c s))^2)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.dist_eq] using hsq.sqrt

end TongWorld
