import TongWorld.Variational

/-! # Variational information-bottleneck flow and finite Gibbs coarse graining -/

namespace TongWorld.MultiscaleVariationalRG

open scoped BigOperators
open Set Filter

noncomputable section

def ibModeObj (s lam u : ℝ) : ℝ :=
  (1 / 2) * (-Real.log (1 - s * u) + lam * Real.log (1 - u))

def rgFlowMap (lam s : ℝ) : ℝ :=
  if lam < s then (s - lam) / (1 - lam) else 0

def optimalFidelity (s lam : ℝ) : ℝ :=
  if lam < s then (s - lam) / (s * (1 - lam)) else 0

private theorem ib_derivative {s lam u : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hu : u ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (ibModeObj s lam)
      ((s - lam - s * (1 - lam) * u) / (2 * (1 - s * u) * (1 - u))) u := by
  have h₁ : 0 < 1 - s*u := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hu.2.le)]
  have h₂ : 0 < 1 - u := sub_pos.mpr hu.2
  have hd₁ := ((hasDerivAt_const u (1 : ℝ)).sub
    ((hasDerivAt_id u).const_mul s)).log h₁.ne'
  have hd₂ := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h₂.ne'
  convert (hd₁.neg.add (hd₂.const_mul lam)).const_mul (1/2 : ℝ) using 1
  field_simp
  ring

theorem ibMode_unique_global_maximizer {s lam : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hlam : 0 < lam) (hlam' : lam < 1) :
    optimalFidelity s lam ∈ Ico (0 : ℝ) 1 ∧
    (∀ u ∈ Ico (0 : ℝ) 1, u ≠ optimalFidelity s lam →
      ibModeObj s lam u < ibModeObj s lam (optimalFidelity s lam)) ∧
    s * optimalFidelity s lam = rgFlowMap lam s := by
  let v := optimalFidelity s lam
  have hv : v ∈ Ico (0 : ℝ) 1 := by
    by_cases h : lam < s
    · have hp : 0 < s * (1 - lam) := mul_pos (hlam.trans h) (sub_pos.mpr hlam')
      simp only [v, optimalFidelity, if_pos h, mem_Ico]
      refine ⟨(div_pos (sub_pos.mpr h) hp).le, (div_lt_iff₀ hp).mpr ?_⟩
      nlinarith [mul_pos hlam (sub_pos.mpr hs')]
    · simp [v, optimalFidelity, h]
  have hright {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (huv : v < u) :
      ibModeObj s lam u < ibModeObj s lam v := by
    apply (strictAntiOn_of_deriv_neg (convex_Icc v u) ?_ ?_)
      (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
    · exact fun x hx => (ib_derivative hs hs' ⟨hv.1.trans hx.1, hx.2.trans_lt hu.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hv.1.trans hx.1.le, hx.2.trans hu.2⟩
      rw [(ib_derivative hs hs' hx').deriv]
      have hp : 0 < 1 - s*x := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hx'.2.le)]
      apply div_neg_of_neg_of_pos _ (mul_pos (mul_pos (by norm_num) hp) (sub_pos.mpr hx'.2))
      by_cases h : lam < s
      · have hpos : 0 < s * (1 - lam) := mul_pos (hlam.trans h) (sub_pos.mpr hlam')
        have hlt := (div_lt_iff₀ hpos).mp (by simpa [v, optimalFidelity, h] using hx.1)
        linarith
      · have hxe : 0 < x := hv.1.trans_lt hx.1
        rcases eq_or_lt_of_le (le_of_not_gt h) with he | he
        · have := mul_pos (mul_pos (he.symm ▸ hlam) (sub_pos.mpr hlam')) hxe
          linarith
        · have := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hlam'.le)) hxe.le
          linarith
  have hleft {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (huv : u < v) :
      ibModeObj s lam u < ibModeObj s lam v := by
    have h : lam < s := by
      by_contra hn
      exact (not_lt_of_ge hu.1) (by simpa [v, optimalFidelity, hn] using huv)
    have hpos : 0 < s * (1 - lam) := mul_pos (hlam.trans h) (sub_pos.mpr hlam')
    apply (strictMonoOn_of_deriv_pos (convex_Icc u v) ?_ ?_)
      (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
    · exact fun x hx => (ib_derivative hs hs' ⟨hu.1.trans hx.1, hx.2.trans_lt hv.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hu.1.trans hx.1.le, hx.2.trans hv.2⟩
      rw [(ib_derivative hs hs' hx').deriv]
      have hp : 0 < 1 - s*x := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hx'.2.le)]
      have hlt := (lt_div_iff₀ hpos).mp (by simpa [v, optimalFidelity, h] using hx.2)
      exact div_pos (by linarith) (mul_pos (mul_pos (by norm_num) hp) (sub_pos.mpr hx'.2))
  refine ⟨hv, fun u hu hne => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact hleft hu h
    · exact hright hu h
  · by_cases h : lam < s
    · simp only [optimalFidelity, rgFlowMap, if_pos h]
      field_simp [(hlam.trans h).ne', (sub_pos.mpr hlam').ne']
      ring
    · simp [optimalFidelity, rgFlowMap, h]

private theorem rg_max {lam : ℝ} (hlam : lam < 1) (s : ℝ) :
    rgFlowMap lam s = max 0 (1 - (1 - s) / (1 - lam)) := by
  have hp := sub_pos.mpr hlam
  by_cases h : lam < s
  · rw [rgFlowMap, if_pos h, max_eq_right]
    · field_simp
    · have := (div_lt_one hp).mpr (show 1-s < 1-lam by linarith)
      linarith
  · rw [rgFlowMap, if_neg h, max_eq_left]
    have := (one_le_div hp).mpr (show 1-lam ≤ 1-s by linarith)
    linarith

theorem rgFlowMap_semigroup_closure {lam₁ lam₂ : ℝ} (h₁' : lam₁ < 1)
    (h₂ : 0 ≤ lam₂) (h₂' : lam₂ < 1) (s : ℝ) :
    rgFlowMap lam₂ (rgFlowMap lam₁ s) =
    rgFlowMap (1 - (1 - lam₁) * (1 - lam₂)) s := by
  have hp₁ := sub_pos.mpr h₁'
  have hp₂ := sub_pos.mpr h₂'
  have hp := mul_pos hp₁ hp₂
  rw [rg_max (by linarith : 1 - (1 - lam₁) * (1 - lam₂) < 1),
    rg_max h₁']
  by_cases hs : lam₁ ≤ s
  · have hq := (div_le_one hp₁).mpr (show 1-s ≤ 1-lam₁ by linarith)
    rw [max_eq_right (by linarith : 0 ≤ 1 - (1-s)/(1-lam₁)), rg_max h₂']
    congr 1
    rw [show 1 - (1 - (1 - lam₁) * (1 - lam₂)) = (1 - lam₁) * (1 - lam₂) by ring]
    rw [sub_sub_cancel, div_div]
  · have hq := (one_le_div hp₁).mpr (show 1-lam₁ ≤ 1-s by linarith)
    rw [max_eq_left (by linarith : 1 - (1-s)/(1-lam₁) ≤ 0)]
    have hp' : (1-lam₁) * (1-lam₂) ≤ 1-s := by
      nlinarith [mul_nonneg hp₁.le h₂]
    rw [rgFlowMap, if_neg (by linarith : ¬ lam₂ < 0), max_eq_left]
    have := (one_le_div (show 0 < 1 - (1 - (1 - lam₁) * (1 - lam₂)) by linarith)).mpr
      (show 1 - (1 - (1 - lam₁) * (1 - lam₂)) ≤ 1-s by linarith)
    linarith

private theorem rg_iterate {lam : ℝ} (hlam : 0 ≤ lam) (hlam' : lam < 1)
    (L : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (rgFlowMap lam)^[L] s = rgFlowMap (1 - (1 - lam)^L) s := by
  induction L with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, sub_self, rgFlowMap]
    rcases eq_or_lt_of_le hs with rfl | h <;> simp [*]
  | succ L ih =>
    rw [Function.iterate_succ_apply', ih, rgFlowMap_semigroup_closure]
    · rw [pow_succ]; ring_nf
    · have hp : 0 < (1-lam)^L := pow_pos (sub_pos.mpr hlam') _
      linarith
    · exact hlam
    · exact hlam'

theorem rgFlowMap_fixed_points_and_stability {lam : ℝ} (hlam : 0 < lam) (hlam' : lam < 1) :
    rgFlowMap lam 0 = 0 ∧ rgFlowMap lam 1 = 1 ∧
    HasDerivAt (rgFlowMap lam) (1 / (1-lam)) 1 ∧ 1 < 1 / (1-lam) ∧
    ∀ s ∈ Ico (0 : ℝ) 1, ∃ L : ℕ, (rgFlowMap lam)^[L] s = 0 := by
  refine ⟨by simp [rgFlowMap, not_lt_of_ge hlam.le], by simp [rgFlowMap, hlam', (sub_pos.mpr hlam').ne'],
    ?_, (lt_div_iff₀ (sub_pos.mpr hlam')).mpr (by linarith), ?_⟩
  · apply (((hasDerivAt_id (1 : ℝ)).sub_const lam).div_const (1-lam)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hlam'] with x hx
    exact if_pos hx
  · intro s hs
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hs.2) (show 1-lam < 1 by linarith)
    refine ⟨L, ?_⟩
    rw [rg_iterate hlam.le hlam' L hs.1, rgFlowMap, if_neg (by linarith)]

def rgStepFlow (t : ℝ) (L : ℕ) (s : ℝ) : ℝ :=
  (rgFlowMap (1 - Real.exp (-t / L)))^[L] s

theorem rg_continuum_flow_limit {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 0 < L)
    {s : ℝ} (hs : 0 ≤ s) :
    rgStepFlow t L s = max 0 (1 - (1-s) * Real.exp t) := by
  have hLc : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hpow : Real.exp (-t / L)^L = Real.exp (-t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  unfold rgStepFlow
  have hexp : Real.exp (-t / L) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (Nat.cast_nonneg L))
  rw [rg_iterate (by linarith)
    (by linarith [Real.exp_pos (-t / L)]) L hs]
  simp only [sub_sub_cancel, hpow]
  rw [rg_max (by linarith [Real.exp_pos (-t)]), sub_sub_cancel, Real.exp_neg, div_inv_eq_mul]

/-- A sequence of positive cutoffs has the same effect as its product cutoff. -/
theorem rgFlowMap_iterated_cutoffs (ls : List ℝ)
    (hl : ∀ lam ∈ ls, lam ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    ls.foldl (fun r lam => rgFlowMap lam r) s =
      rgFlowMap (1 - (ls.map fun lam => 1-lam).prod) s := by
  have hprod (xs : List ℝ) (h : ∀ lam ∈ xs, lam ∈ Ioo (0 : ℝ) 1) :
      0 < (xs.map fun lam => 1-lam).prod ∧ (xs.map fun lam => 1-lam).prod ≤ 1 := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨ha, ha'⟩ := h a (by simp)
      obtain ⟨hp, hp'⟩ := ih (fun x hx => h x (by simp [hx]))
      simp only [List.map_cons, List.prod_cons]
      exact ⟨mul_pos (sub_pos.mpr ha') hp,
        mul_le_one₀ (by linarith) hp.le hp'⟩
  induction ls generalizing s with
  | nil =>
    have h : rgFlowMap 0 s = s := by
      rcases eq_or_lt_of_le hs with rfl | hp <;> simp [rgFlowMap, *]
    simpa using h.symm
  | cons a ls ih =>
    have ha := hl a (by simp)
    have hls (x : ℝ) (hx : x ∈ ls) := hl x (by simp [hx])
    have hp := hprod ls hls
    have hr : 0 ≤ rgFlowMap a s := by rw [rg_max ha.2]; exact le_max_left _ _
    rw [List.foldl_cons, ih hls hr,
      rgFlowMap_semigroup_closure ha.2 (by linarith [hp.2]) (by linarith [hp.1])]
    simp

theorem rg_continuum_active_derivative {s t : ℝ}
    (ht : 0 < 1 - (1-s)*Real.exp t) :
    HasDerivAt (fun t => max 0 (1 - (1-s)*Real.exp t))
      (-(1 - max 0 (1 - (1-s)*Real.exp t))) t := by
  rw [max_eq_right ht.le, show -(1 - (1 - (1-s)*Real.exp t)) = -(1-s)*Real.exp t by ring]
  have hd := (hasDerivAt_const t (1:ℝ)).sub ((Real.hasDerivAt_exp t).const_mul (1-s))
  have hpos : ∀ᶠ y in nhds t, 0 < 1 - (1-s)*Real.exp y :=
    hd.continuousAt.eventually (lt_mem_nhds ht)
  convert hd.congr_of_eventuallyEq
    (hpos.mono fun _ hy => max_eq_right hy.le) using 1
  ring

def retainedModeCount {d : ℕ} (s : Fin d → ℝ) (lam : ℝ) (L : ℕ) : ℕ :=
  (Finset.univ.filter fun k => 0 < (rgFlowMap lam)^[L] (s k)).card

theorem exchangeable_spectrum_at_most_one_scale (d : ℕ) (lam s : ℝ) (L : ℕ) :
    retainedModeCount (fun _ : Fin d => s) lam L =
      if 0 < (rgFlowMap lam)^[L] s then d else 0 := by
  unfold retainedModeCount
  split_ifs with h <;> simp [h]

theorem exchangeable_spectrum_strict_drop_unique (d : ℕ) {lam s : ℝ} (hl : 0 < lam)
    {L M : ℕ} (hLM : L < M)
    (hdrop : retainedModeCount (fun _ : Fin d => s) lam (L+1) <
      retainedModeCount (fun _ : Fin d => s) lam L) :
    retainedModeCount (fun _ : Fin d => s) lam (M+1) =
      retainedModeCount (fun _ : Fin d => s) lam M := by
  simp only [exchangeable_spectrum_at_most_one_scale] at hdrop ⊢
  have h0 : ¬ 0 < (rgFlowMap lam)^[L+1] s := by
    intro h
    rw [if_pos h] at hdrop
    split_ifs at hdrop <;> omega
  have hall (n : ℕ) : (rgFlowMap lam)^[L+1+n] s ≤ 0 := by
    induction n with
    | zero => simpa using le_of_not_gt h0
    | succ n ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply']
      simp [rgFlowMap, not_lt_of_ge (ih.trans hl.le)]
  have hm := hall (M-(L+1))
  have hm' := hall (M+1-(L+1))
  rw [Nat.add_sub_of_le (by omega)] at hm hm'
  rw [if_neg (not_lt_of_ge hm'), if_neg (not_lt_of_ge hm)]

def powerSpectrum (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

private theorem powerSpectrum_active {lam : ℝ} (hl : 0 ≤ lam) (hl' : lam < 1)
    (l k : ℕ) :
    0 < (rgFlowMap lam)^[l] (powerSpectrum k) ↔
      ((1-lam)^l)⁻¹ < (k : ℝ) + 2 := by
  have hk : 0 < (k : ℝ) + 2 := by positivity
  have hp := pow_pos (sub_pos.mpr hl') l
  have hs : 0 ≤ powerSpectrum k := by
    unfold powerSpectrum
    have := (div_le_one hk).mpr (show 1 ≤ (k : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  rw [rg_iterate hl hl' l hs, rgFlowMap]
  have ht : 1 - (1-lam)^l < powerSpectrum k ↔ ((1-lam)^l)⁻¹ < (k : ℝ) + 2 := by
    unfold powerSpectrum
    rw [show 1 - (1-lam)^l < 1 - 1/((k : ℝ)+2) ↔
      1/((k : ℝ)+2) < (1-lam)^l by constructor <;> intro h <;> linarith,
      div_lt_iff₀ hk, ← one_div ((1-lam)^l), div_lt_iff₀ hp]
    rw [mul_comm]
  split_ifs with hh
  · have hden : 0 < 1 - (1 - (1-lam)^l) := by linarith
    exact iff_of_true (div_pos (sub_pos.mpr hh) hden) (ht.mp hh)
  · exact iff_of_false (lt_irrefl _) (mt ht.mpr hh)

private theorem powerSpectrum_extinction_bound (d : ℕ) {lam : ℝ} (hl : 0 < lam) :
    ∃ l : ℕ, (1-lam)^l < 1/((d : ℝ)+1) :=
  exists_pow_lt_of_lt_one (by positivity) (by linarith)

def emergentScaleDepth (d : ℕ) (lam : ℝ) : ℕ :=
  if h : 0 < lam then
    let n := Nat.find (powerSpectrum_extinction_bound d h)
    (Finset.range n |>.filter fun l =>
      0 < retainedModeCount (fun k : Fin d => powerSpectrum k) lam (l+1) ∧
      retainedModeCount (fun k : Fin d => powerSpectrum k) lam (l+1) <
      retainedModeCount (fun k : Fin d => powerSpectrum k) lam l).card
  else 0

/-- The scale count differs from its logarithmic prediction by a bounded
amount, with a constant depending only on the step cutoff. -/
theorem rg_emergent_depth_log_bound {lam : ℝ} (hl : 0 < lam) (hl' : lam < 1) :
    ∃ C : ℝ, ∀ d : ℕ,
      |(emergentScaleDepth d lam : ℝ) - Real.log ((d : ℝ)+1) / (-Real.log (1-lam))|
        ≤ C := by
  have hq : 0 < 1-lam := sub_pos.mpr hl'
  have hq' : 1-lam < 1 := by linarith
  have hκ : 0 < -Real.log (1-lam) := neg_pos.mpr (Real.log_neg hq hq')
  let a (l : ℕ) := ((1-lam)^l)⁻¹
  have hp (l : ℕ) : 0 < (1-lam)^l := pow_pos hq l
  have ha (l : ℕ) : 0 < a l := inv_pos.mpr (hp l)
  have han (l : ℕ) : a (l+1) = a l / (1-lam) := by
    simp [a, pow_succ, mul_inv_rev, div_eq_mul_inv, mul_comm]
  have hmono (l : ℕ) : a l ≤ a (l+1) := by
    rw [han, le_div_iff₀ hq]
    nlinarith [mul_pos hl (ha l)]
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show 0 < lam/2 by positivity) hq'
  have hgap (l : ℕ) (hl₀ : n₀ ≤ l) : a l + 2 ≤ a (l+1) := by
    have hpow := pow_le_pow_of_le_one hq.le hq'.le hl₀
    have hlarge : 2 ≤ a l * lam := by
      dsimp [a]
      rw [← div_eq_inv_mul, le_div_iff₀ (hp l)]
      linarith
    rw [han, le_div_iff₀ hq]
    nlinarith
  refine ⟨(n₀ : ℝ)+2, fun d => ?_⟩
  let H := Real.log ((d : ℝ)+1) / (-Real.log (1-lam))
  let n := Nat.find (powerSpectrum_extinction_bound d hl)
  have hH : 0 ≤ H := div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])) hκ.le
  have hthreshold (l : ℕ) : a l < (d : ℝ)+1 ↔ (l : ℝ) < H := by
    rw [← Real.log_lt_log_iff (ha l) (by positivity : 0 < (d : ℝ)+1)]
    dsimp only [H, a]
    rw [Real.log_inv, Real.log_pow, lt_div_iff₀ hκ]
    rw [mul_neg]
  have hcut (l : ℕ) : (1-lam)^l < 1/((d : ℝ)+1) ↔ H < (l : ℝ) := by
    unfold H
    rw [← Real.log_lt_log_iff (hp l) (by positivity : 0 < 1/((d : ℝ)+1)),
      Real.log_pow, Real.log_div one_ne_zero (by positivity), Real.log_one,
      zero_sub, div_lt_iff₀ hκ, mul_neg]
    constructor <;> intro h <;> linarith only [h]
  have hn : n ≤ ⌊H⌋₊ + 1 := Nat.find_min'
    (powerSpectrum_extinction_bound d hl) ((hcut _).mpr (by
      push_cast
      exact Nat.lt_floor_add_one H))
  have hnH : H < n := (hcut _).mp (Nat.find_spec (powerSpectrum_extinction_bound d hl))
  let S (l : ℕ) : Finset (Fin d) := Finset.univ.filter fun i => a l < (i.val : ℝ) + 2
  have hS (l : ℕ) : retainedModeCount (fun i : Fin d => powerSpectrum i) lam l = (S l).card := by
    unfold retainedModeCount S
    congr 1
    ext i
    simp [powerSpectrum_active hl.le hl', a]
  have hupper : emergentScaleDepth d lam ≤ n := by
    rw [emergentScaleDepth, dif_pos hl, ← Finset.card_range n]
    exact Finset.card_filter_le _ _
  have hlower : ⌊H⌋₊ - 1 - n₀ ≤ emergentScaleDepth d lam := by
    rw [emergentScaleDepth, dif_pos hl, ← Nat.card_Ico]
    apply Finset.card_le_card
    intro l hmem
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hmem
    have hnext : a (l+1) < (d : ℝ)+1 := (hthreshold _).mpr
      (lt_of_lt_of_le (by exact_mod_cast (show l+1 < ⌊H⌋₊ by omega)) (Nat.floor_le hH))
    have hd : 0 < d := by
      by_cases hzero : d = 0
      · have hh : H = 0 := by simp [H, hzero]
        rw [hh, Nat.floor_zero] at hhi
        omega
      · exact Nat.pos_of_ne_zero hzero
    let top : Fin d := ⟨d-1, by omega⟩
    have htop : top ∈ S (l+1) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change a (l+1) < ((d-1 : ℕ) : ℝ)+2
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      linarith
    let k := ⌊a l⌋₊
    have hk : a l < (k : ℝ) + 2 := (Nat.lt_floor_add_one (a l)).trans (by dsimp [k]; linarith)
    have hk' : (k : ℝ) + 2 ≤ a (l+1) :=
      (add_le_add_right (Nat.floor_le (ha l).le) 2).trans (hgap l hlo)
    have hkd : k < d := by
      exact_mod_cast (show (k : ℝ) < (d : ℝ) by linarith)
    let i : Fin d := ⟨k, hkd⟩
    have hss : S (l+1) ⊂ S l := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmono l).trans_lt (Finset.mem_filter.mp hi).2⟩, ?_⟩
      intro he
      have hi : i ∈ S l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [← he] at hi
      exact (not_lt_of_ge hk') (Finset.mem_filter.mp hi).2
    have hln : l < n := by
      exact_mod_cast ((show (l : ℝ) < H by
        exact (show (l:ℝ) < (⌊H⌋₊ : ℕ) by exact_mod_cast (show l < ⌊H⌋₊ by omega)).trans_le
          (Nat.floor_le hH)).trans hnH)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hln, by
      rw [hS, hS]
      exact ⟨Finset.card_pos.mpr ⟨top, htop⟩, Finset.card_lt_card hss⟩⟩
  have hlow : (⌊H⌋₊ : ℝ) ≤ (emergentScaleDepth d lam : ℝ) + 1 + n₀ := by
    exact_mod_cast (show ⌊H⌋₊ ≤ emergentScaleDepth d lam + 1 + n₀ by omega)
  have hup : (emergentScaleDepth d lam : ℝ) ≤ (⌊H⌋₊ : ℝ) + 1 := by
    exact_mod_cast hupper.trans hn
  change |(emergentScaleDepth d lam : ℝ) - H| ≤ _
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one H],
    by linarith [Nat.floor_le hH, Nat.cast_nonneg (α := ℝ) n₀]⟩

theorem rg_emergent_depth_unbounded {lam : ℝ} (hl : 0 < lam) (hl' : lam < 1) :
    Tendsto (fun d => emergentScaleDepth d lam) atTop atTop := by
  obtain ⟨C, hC⟩ := rg_emergent_depth_log_bound hl hl'
  have hκ : 0 < -Real.log (1-lam) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hl') (by linarith))
  have ht : Tendsto (fun d : ℕ => Real.log ((d:ℝ)+1)/(-Real.log (1-lam))) atTop atTop :=
    Tendsto.atTop_div_const hκ (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  apply tendsto_atTop.2
  intro N
  filter_upwards [(tendsto_atTop.1 ht) ((N : ℝ)+C)] with d hd
  exact_mod_cast (show (N:ℝ) ≤ (emergentScaleDepth d lam : ℝ) by
    linarith only [hd, (abs_le.mp (hC d)).1])

def freeEnergy {X : Type*} [Fintype X] (β : ℝ) (μ A q : X → ℝ) : ℝ :=
  (∑ x, q x * A x) + (1/β) * finiteKL q μ

def gibbsDist {X : Type*} [Fintype X] (β : ℝ) (μ A : X → ℝ) : X → ℝ :=
  gibbsLaw (fun x => μ x * Real.exp (-β * A x))

theorem gibbs_variational_exact_identity {X : Type*} [Fintype X] [Nonempty X]
    {β : ℝ} (hβ : 0 < β) (μ A q : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (hq : ∑ x, q x = 1) :
    freeEnergy β μ A q =
      -(1/β) * Real.log (∑ x, μ x * Real.exp (-β * A x)) +
        (1/β) * finiteKL q (gibbsDist β μ A) := by
  let w : X → ℝ := fun x => μ x * Real.exp (-β * A x)
  have hw (x : X) : 0 < w x := mul_pos (hμ x) (Real.exp_pos _)
  have h := gibbs_variational_identity w q hw hq
  have hlog (x : X) : Real.log (w x) = Real.log (μ x) - β * A x := by
    dsimp [w]
    rw [Real.log_mul (hμ x).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  change freeEnergy β μ A q = -(1/β) * Real.log (finitePartition w) +
    (1/β) * finiteKL q (gibbsLaw w)
  rw [show finiteKL q (gibbsLaw w) = TongWorld.freeEnergy w q +
      Real.log (finitePartition w) by linarith]
  unfold freeEnergy TongWorld.freeEnergy finiteKL
  simp_rw [hlog, neg_sub, mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
    mul_comm _ β, mul_assoc β, ← Finset.mul_sum]
  field_simp
  ring

theorem gibbs_variational_unique_minimizer {X : Type*} [Fintype X] [Nonempty X]
    {β : ℝ} (hβ : 0 < β) (μ A q : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (hq : ∀ x, 0 ≤ q x) (hqsum : ∑ x, q x = 1) :
    freeEnergy β μ A (gibbsDist β μ A) ≤ freeEnergy β μ A q ∧
      (freeEnergy β μ A q = freeEnergy β μ A (gibbsDist β μ A) ↔
        q = gibbsDist β μ A) := by
  have hw (x : X) : 0 < μ x * Real.exp (-β * A x) := mul_pos (hμ x) (Real.exp_pos _)
  have hg : ∑ x, gibbsDist β μ A x = 1 := gibbsLaw_sum _ hw
  have hpos := gibbsLaw_pos _ hw
  rw [gibbs_variational_exact_identity hβ μ A q hμ hqsum,
    gibbs_variational_exact_identity hβ μ A _ hμ hg]
  have hself : finiteKL (gibbsDist β μ A) (gibbsDist β μ A) = 0 := by simp [finiteKL]
  rw [hself, mul_zero, add_zero]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity)
    (finiteKL_nonneg _ _ hq hpos hqsum hg)), ?_⟩
  rw [add_eq_left, mul_eq_zero, or_iff_right (by positivity : (1/β) ≠ 0)]
  exact finiteKL_eq_zero_iff _ _ hq hpos hqsum hg

section Fibers

variable {X Y : Type*} [Fintype X] [DecidableEq Y] (π : X → Y)

def pushforward (μ : X → ℝ) (y : Y) : ℝ :=
  ∑ x : {x : X // π x = y}, μ x

def condDist (μ : X → ℝ) (y : Y) (x : {x : X // π x = y}) : ℝ :=
  μ x / pushforward π μ y

private theorem pushforward_pos (μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (y : Y) [Nonempty {x : X // π x = y}] : 0 < pushforward π μ y := by
  classical
  exact Finset.sum_pos (fun x _ => hμ x) Finset.univ_nonempty

private theorem condDist_sum (μ : X → ℝ) {y : Y} (hy : pushforward π μ y ≠ 0) :
    ∑ x : {x : X // π x = y}, condDist π μ y x = 1 := by
  classical
  simp only [condDist, ← Finset.sum_div]
  exact div_self hy

def fiberPartition (β : ℝ) (μ A : X → ℝ) (y : Y) : ℝ :=
  ∑ x : {x : X // π x = y}, condDist π μ y x * Real.exp (-β * A x)

def coarseAction (β : ℝ) (μ A : X → ℝ) (y : Y) : ℝ :=
  -(1/β) * Real.log (fiberPartition π β μ A y)

def condGibbs (β : ℝ) (μ A : X → ℝ) (y : Y) (x : {x : X // π x = y}) : ℝ :=
  condDist π μ y x * Real.exp (β * (coarseAction π β μ A y - A x))

private theorem fiberPartition_pos (β : ℝ) (μ A : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (y : Y) [Nonempty {x : X // π x = y}] : 0 < fiberPartition π β μ A y := by
  classical
  exact Finset.sum_pos (fun x _ => mul_pos (div_pos (hμ x) (pushforward_pos π μ hμ y))
    (Real.exp_pos _)) Finset.univ_nonempty

private theorem coarseAction_mono {β : ℝ} (hβ : 0 < β) (μ A B : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (y : Y) [Nonempty {x : X // π x = y}]
    (hAB : ∀ x : {x : X // π x = y}, A x ≤ B x) :
    coarseAction π β μ A y ≤ coarseAction π β μ B y := by
  classical
  have hsum : fiberPartition π β μ B y ≤ fiberPartition π β μ A y := by
    unfold fiberPartition
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (div_nonneg (hμ x).le (pushforward_pos π μ hμ y).le)
    exact mul_le_mul_of_nonpos_left (hAB x) (neg_nonpos.mpr hβ.le)
  unfold coarseAction
  exact mul_le_mul_of_nonpos_left (Real.log_le_log
    (fiberPartition_pos π β μ B hμ y) hsum) (neg_nonpos.mpr (by positivity))

private theorem coarseAction_shift {β : ℝ} (hβ : 0 < β) (μ A : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (y : Y) [Nonempty {x : X // π x = y}] (c : ℝ) :
    coarseAction π β μ (fun x => A x + c) y = coarseAction π β μ A y + c := by
  classical
  have he : fiberPartition π β μ (fun x => A x + c) y =
      fiberPartition π β μ A y * Real.exp (-β*c) := by
    unfold fiberPartition
    simp only [mul_add, Real.exp_add, mul_assoc, Finset.sum_mul]
  simp only [coarseAction, he, Real.log_mul (fiberPartition_pos π β μ A hμ y).ne'
    (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

theorem coarseAction_nonexpansive {β : ℝ} (hβ : 0 < β) (μ A B : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (y : Y) [Nonempty {x : X // π x = y}]
    {r : ℝ} (h : ∀ x : {x : X // π x = y}, |A x - B x| ≤ r) :
    |coarseAction π β μ A y - coarseAction π β μ B y| ≤ r := by
  have h₁ := coarseAction_mono π hβ μ A (fun x => B x + r) hμ y
    (fun x => by dsimp; linarith [(abs_le.mp (h x)).2])
  have h₂ := coarseAction_mono π hβ μ B (fun x => A x + r) hμ y
    (fun x => by dsimp; linarith [(abs_le.mp (h x)).1])
  rw [coarseAction_shift π hβ μ B hμ] at h₁
  rw [coarseAction_shift π hβ μ A hμ] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [Fintype Y]

def condGap (β : ℝ) (μ A q : X → ℝ) : ℝ :=
  (1/β) * ∑ y, pushforward π q y *
    finiteKL (condDist π q y) (condGibbs π β μ A y)

private theorem pushforward_sum (f : X → ℝ) :
    ∑ y, pushforward π f y = ∑ x, f x := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ π f]
  apply Finset.sum_congr rfl
  intro y _
  exact (Finset.sum_subtype _ (by simp) f).symm

omit [Fintype Y] in
private theorem condGibbs_eq_gibbsDist {β : ℝ} (hβ : 0 < β)
    (μ A : X → ℝ) (hμ : ∀ x, 0 < μ x) (y : Y)
    [Nonempty {x : X // π x = y}] :
    condGibbs π β μ A y = gibbsDist β (condDist π μ y) (fun x => A x) := by
  classical
  funext x
  have hp := fiberPartition_pos π β μ A hμ y
  change condDist π μ y x * Real.exp
    (β * (-(1/β) * Real.log (fiberPartition π β μ A y) - A x)) =
      (condDist π μ y x * Real.exp (-β * A x)) / fiberPartition π β μ A y
  have he : β * (-(1/β) * Real.log (fiberPartition π β μ A y) - A x) =
      -Real.log (fiberPartition π β μ A y) + -β * A x := by
    field_simp
    ring
  rw [he, Real.exp_add, Real.exp_neg, Real.exp_log hp]
  ring

omit [Fintype Y] in
private theorem fiber_free_energy_decomposition {β : ℝ} (hβ : 0 < β)
    (μ A q : X → ℝ) (hμ : ∀ x, 0 < μ x) (hq : ∀ x, 0 ≤ q x)
    (y : Y) [Nonempty {x : X // π x = y}] :
    pushforward π (fun x => q x * A x + (1/β) * (q x *
      (Real.log (q x) - Real.log (μ x)))) y =
      pushforward π q y * coarseAction π β μ A y +
      (1/β) * (pushforward π q y * (Real.log (pushforward π q y) -
          Real.log (pushforward π μ y))) +
      (1/β) * (pushforward π q y * finiteKL (condDist π q y) (condGibbs π β μ A y)) := by
  classical
  let Q := pushforward π q y
  let M := pushforward π μ y
  have hM : 0 < M := pushforward_pos π μ hμ y
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun x _ => hq x
  rcases eq_or_lt_of_le hQ with hzero | hpos
  · have hqx (x : {x : X // π x = y}) : q x = 0 := by
      have hle : q x ≤ Q := Finset.single_le_sum (f := fun z : {x : X // π x = y} => q z) (fun z _ => hq z) (Finset.mem_univ x)
      linarith [hq x]
    change (∑ x : {x : X // π x = y}, (q x * A x + (1/β) * (q x *
        (Real.log (q x) - Real.log (μ x))))) = _
    rw [show pushforward π q y = 0 from hzero.symm]
    simp [hqx]
  · have hcond (x : {x : X // π x = y}) : 0 < condDist π μ y x :=
      div_pos (hμ x) hM
    have hsum := condDist_sum π q (y := y) hpos.ne'
    have hi := gibbs_variational_exact_identity hβ (condDist π μ y)
      (fun x => A x) (condDist π q y) hcond hsum
    change freeEnergy β (condDist π μ y) (fun x => A x) (condDist π q y) =
      coarseAction π β μ A y + 1/β * finiteKL (condDist π q y)
        (gibbsDist β (condDist π μ y) (fun x => A x)) at hi
    rw [← condGibbs_eq_gibbsDist π hβ μ A hμ y] at hi
    have hweight (x : {x : X // π x = y}) : q x = Q * condDist π q y x := by
      change q x = Q * (q x / Q)
      field_simp
    have hlog (x : {x : X // π x = y}) :
        q x * (Real.log (q x) - Real.log (μ x)) =
        Q * (condDist π q y x *
          (Real.log (condDist π q y x) - Real.log (condDist π μ y x))) +
        q x * (Real.log Q - Real.log M) := by
      by_cases hx : q x = 0
      · simp [condDist, hx]
      · have hlq : Real.log (condDist π q y x) = Real.log (q x) - Real.log Q :=
          Real.log_div hx hpos.ne'
        have hlm : Real.log (condDist π μ y x) = Real.log (μ x) - Real.log M :=
          Real.log_div (hμ x).ne' hM.ne'
        rw [hlq, hlm, ← mul_assoc, ← hweight]
        ring
    have henergy : (∑ x : {x : X // π x = y}, q x * A x) =
        Q * ∑ x : {x : X // π x = y}, condDist π q y x * A x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, ← hweight]
    change (∑ x : {x : X // π x = y}, (q x * A x + (1/β) * (q x *
        (Real.log (q x) - Real.log (μ x))))) =
        Q * coarseAction π β μ A y + (1/β) * (Q * (Real.log Q - Real.log M)) +
          (1/β) * (Q * finiteKL (condDist π q y) (condGibbs π β μ A y))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hlog, ← Finset.sum_mul, henergy]
    change Q * (∑ x : {x : X // π x = y}, condDist π q y x * A x) +
      (1/β) * (Q * finiteKL (condDist π q y) (condDist π μ y) + Q * (Real.log Q - Real.log M)) = _
    unfold freeEnergy at hi
    linear_combination Q * hi

theorem one_step_free_energy_decomposition {β : ℝ} (hβ : 0 < β)
    (μ A q : X → ℝ) (hμ : ∀ x, 0 < μ x) (hq : ∀ x, 0 ≤ q x)
    (hπ : Function.Surjective π) :
    freeEnergy β μ A q =
      freeEnergy β (pushforward π μ) (coarseAction π β μ A) (pushforward π q) +
        condGap π β μ A q := by
  classical
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset Y)) rfl
    (fun y _ => by
      obtain ⟨x, hx⟩ := hπ y
      letI : Nonempty {x : X // π x = y} := ⟨⟨x, hx⟩⟩
      exact fiber_free_energy_decomposition π hβ μ A q hμ hq y)
  rw [pushforward_sum] at h
  simpa [freeEnergy, finiteKL, condGap, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_assoc] using h

theorem condGap_nonneg_and_eq_zero {β : ℝ} (hβ : 0 < β)
    (μ A q : X → ℝ) (hμ : ∀ x, 0 < μ x) (hq : ∀ x, 0 ≤ q x)
    (hπ : Function.Surjective π) :
    0 ≤ condGap π β μ A q ∧ (condGap π β μ A q = 0 ↔
      ∀ y, 0 < pushforward π q y → condDist π q y = condGibbs π β μ A y) := by
  classical
  have hmass (y : Y) : 0 ≤ pushforward π q y := Finset.sum_nonneg fun x _ => hq x
  have hlocal (y : Y) (hy : 0 < pushforward π q y) :
      0 ≤ finiteKL (condDist π q y) (condGibbs π β μ A y) ∧
      (finiteKL (condDist π q y) (condGibbs π β μ A y) = 0 ↔
        condDist π q y = condGibbs π β μ A y) := by
    obtain ⟨x, hx⟩ := hπ y
    letI : Nonempty {x : X // π x = y} := ⟨⟨x, hx⟩⟩
    have hw (z : {x : X // π x = y}) :
        0 < condDist π μ y z * Real.exp (-β * A z) :=
      mul_pos (div_pos (hμ z) (pushforward_pos π μ hμ y)) (Real.exp_pos _)
    rw [condGibbs_eq_gibbsDist π hβ μ A hμ y]
    exact ⟨finiteKL_nonneg _ _ (fun z => div_nonneg (hq z) hy.le) (gibbsLaw_pos _ hw)
      (condDist_sum π q hy.ne') (gibbsLaw_sum _ hw),
      finiteKL_eq_zero_iff _ _ (fun z => div_nonneg (hq z) hy.le) (gibbsLaw_pos _ hw)
        (condDist_sum π q hy.ne') (gibbsLaw_sum _ hw)⟩
  have hterm (y : Y) :
      0 ≤ pushforward π q y * finiteKL (condDist π q y) (condGibbs π β μ A y) := by
    rcases eq_or_lt_of_le (hmass y) with he | hp
    · simp [← he]
    · exact mul_nonneg hp.le (hlocal y hp).1
  unfold condGap
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => hterm y), ?_⟩
  rw [mul_eq_zero, or_iff_right (by positivity : (1/β) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm y)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h y hy
    exact (hlocal y hy).2.mp ((mul_eq_zero.mp (h y)).resolve_left hy.ne')
  · intro h y
    rcases eq_or_lt_of_le (hmass y) with he | hp
    · simp [← he]
    · rw [(hlocal y hp).2.mpr (h y hp), mul_zero]

omit [Fintype Y] in
theorem coarseAction_temperature_limits {y : Y} (μ A : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (xmin : {x : X // π x = y}) (hmin : ∀ x : {x : X // π x = y}, A xmin ≤ A x) :
    (∀ β > 0, A xmin ≤ coarseAction π β μ A y ∧
      coarseAction π β μ A y ≤ ∑ x : {x : X // π x = y}, condDist π μ y x * A x ∧
      coarseAction π β μ A y - A xmin ≤ -(1/β) * Real.log (condDist π μ y xmin)) ∧
    Tendsto (fun β => coarseAction π β μ A y) atTop (nhds (A xmin)) ∧
    Tendsto (fun β => coarseAction π β μ A y) (nhdsWithin 0 (Ioi 0))
      (nhds (∑ x : {x : X // π x = y}, condDist π μ y x * A x)) := by
  letI : Nonempty {x : X // π x = y} := ⟨xmin⟩
  let w := condDist π μ y
  have hw (x : {x : X // π x = y}) : 0 < w x :=
    div_pos (hμ x) (pushforward_pos π μ hμ y)
  have hsum : ∑ x, w x = 1 := condDist_sum π μ (pushforward_pos π μ hμ y).ne'
  have hb (β : ℝ) (hβ : 0 < β) :
      A xmin ≤ coarseAction π β μ A y ∧
      coarseAction π β μ A y ≤ ∑ x : {x : X // π x = y}, w x * A x ∧
      coarseAction π β μ A y - A xmin ≤ -(1/β) * Real.log (w xmin) := by
    have hconst : coarseAction π β μ (fun _ => A xmin) y = A xmin := by
      have he : fiberPartition π β μ (fun _ => A xmin) y = Real.exp (-β * A xmin) := by
        change (∑ x, w x * Real.exp (-β * A xmin)) = _
        rw [← Finset.sum_mul, hsum, one_mul]
      rw [coarseAction, he, Real.log_exp]
      field_simp
    refine ⟨hconst ▸ coarseAction_mono π hβ μ (fun _ => A xmin) A hμ y hmin, ?_, ?_⟩
    · have he := gibbs_variational_exact_identity hβ w (fun x => A x) w hw hsum
      have hne := finiteKL_nonneg w (gibbsDist β w (fun x => A x)) (fun x => (hw x).le)
        (gibbsLaw_pos _ (fun x => mul_pos (hw x) (Real.exp_pos _))) hsum
        (gibbsLaw_sum _ (fun x => mul_pos (hw x) (Real.exp_pos _)))
      change freeEnergy β w (fun x => A x) w = coarseAction π β μ A y +
        (1/β) * finiteKL w (gibbsDist β w (fun x => A x)) at he
      have hh : coarseAction π β μ A y ≤ freeEnergy β w (fun x => A x) w := by
        rw [he]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) hne)
      simpa [freeEnergy, finiteKL] using hh
    · have hle : w xmin * Real.exp (-β * A xmin) ≤ fiberPartition π β μ A y :=
        Finset.single_le_sum (f := fun x => w x * Real.exp (-β * A x))
          (fun x _ => mul_nonneg (hw x).le (Real.exp_pos _).le) (Finset.mem_univ xmin)
      have hl := Real.log_le_log (mul_pos (hw xmin) (Real.exp_pos _)) hle
      rw [Real.log_mul (hw xmin).ne' (Real.exp_pos _).ne', Real.log_exp] at hl
      have hh := mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr (by positivity : 0 ≤ 1/β))
      unfold coarseAction
      have hcancel : -(1/β) * (-β * A xmin) = A xmin := by field_simp
      rw [mul_add, hcancel] at hh
      linarith
  refine ⟨hb, ?_, ?_⟩
  · have ht : Tendsto (fun β : ℝ => A xmin - β⁻¹ * Real.log (w xmin))
        atTop (nhds (A xmin)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.mul_const (Real.log (w xmin)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun β hβ => (hb β hβ).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have h := (hb β hβ).2.2
      rw [one_div, neg_mul] at h
      linarith
  · let E := ∑ x : {x : X // π x = y}, w x * A x
    have hp : HasDerivAt (fun β => fiberPartition π β μ A y) (-E) 0 := by
      rw [show -E = ∑ x : {x : X // π x = y}, w x * (-A x) by simp [E]]
      apply HasDerivAt.sum
      intro x _
      simpa using ((((hasDerivAt_id (0 : ℝ)).neg.mul_const (A x)).exp).const_mul (w x))
    have hp0 : fiberPartition π 0 μ A y = 1 := by
      change (∑ x, w x * Real.exp (-(0 : ℝ) * A x)) = 1
      simpa using hsum
    have hl := hp.log (by rw [hp0]; norm_num)
    rw [hp0, div_one] at hl
    have ht := hl.tendsto_slope_zero_right.neg
    simpa [coarseAction, hp0, div_eq_mul_inv, mul_comm, E, w] using ht

end Fibers

section Towers

variable (X : ℕ → Type*) [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]

/-- Successive resolutions and their reference and candidate laws. -/
structure FiniteTower where
  map : ∀ l, X l → X (l+1)
  surjective : ∀ l, Function.Surjective (map l)
  reference : ∀ l, X l → ℝ
  reference_pos : ∀ l x, 0 < reference l x
  reference_next : ∀ l, reference (l+1) = pushforward (map l) (reference l)
  candidate : ∀ l, X l → ℝ
  candidate_nonneg : ∀ l x, 0 ≤ candidate l x
  candidate_sum : ∀ l, ∑ x, candidate l x = 1
  candidate_next : ∀ l, candidate (l+1) = pushforward (map l) (candidate l)

theorem multiscale_free_energy_telescoping (T : FiniteTower X)
    {β : ℝ} (hβ : 0 < β) (A : ∀ l, X l → ℝ)
    (hA : ∀ l, A (l+1) = coarseAction (T.map l) β (T.reference l) (A l))
    (L : ℕ) :
    freeEnergy β (T.reference 0) (A 0) (T.candidate 0) =
      freeEnergy β (T.reference L) (A L) (T.candidate L) +
        ∑ l ∈ Finset.range L, condGap (T.map l) β (T.reference l) (A l) (T.candidate l) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    have h := one_step_free_energy_decomposition (T.map L) hβ (T.reference L)
      (A L) (T.candidate L) (T.reference_pos L) (T.candidate_nonneg L) (T.surjective L)
    rw [← T.reference_next, ← T.candidate_next, ← hA] at h
    linarith

private theorem tower_partition_invariant (T : FiniteTower X)
    {β : ℝ} (hβ : 0 < β) (A : ∀ l, X l → ℝ)
    (hA : ∀ l, A (l+1) = coarseAction (T.map l) β (T.reference l) (A l))
    (L : ℕ) :
    (∑ x, T.reference L x * Real.exp (-β * A L x)) =
      ∑ x, T.reference 0 x * Real.exp (-β * A 0 x) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [← ih, hA, T.reference_next, ← pushforward_sum (T.map L)]
    apply Finset.sum_congr rfl
    intro y _
    obtain ⟨x, hx⟩ := T.surjective L y
    letI : Nonempty {x : X L // T.map L x = y} := ⟨⟨x, hx⟩⟩
    have hp := pushforward_pos (T.map L) (T.reference L) (T.reference_pos L) y
    have hz := fiberPartition_pos (T.map L) β (T.reference L) (A L) (T.reference_pos L) y
    rw [coarseAction, show -β * (-(1/β) * Real.log
      (fiberPartition (T.map L) β (T.reference L) (A L) y)) =
        Real.log (fiberPartition (T.map L) β (T.reference L) (A L) y) by
          field_simp, Real.exp_log hz]
    change pushforward (T.map L) (T.reference L) y *
      (∑ z : {x : X L // T.map L x = y},
        T.reference L z / pushforward (T.map L) (T.reference L) y * Real.exp (-β * A L z)) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    field_simp

theorem greedy_to_global_iff_exact_marginalization (T : FiniteTower X)
    {β : ℝ} (hβ : 0 < β) (A : ∀ l, X l → ℝ)
    (hA : ∀ l, A (l+1) = coarseAction (T.map l) β (T.reference l) (A l))
    (L : ℕ) :
    T.candidate 0 = gibbsDist β (T.reference 0) (A 0) ↔
      T.candidate L = gibbsDist β (T.reference L) (A L) ∧
      ∀ l < L, condGap (T.map l) β (T.reference l) (A l) (T.candidate l) = 0 := by
  have hnonempty (l : ℕ) : Nonempty (X l) := by
    by_contra! h
    letI : IsEmpty (X l) := not_nonempty_iff.mp h
    simpa using T.candidate_sum l
  have hf (l : ℕ) := by
    letI := hnonempty l
    exact gibbs_variational_exact_identity hβ (T.reference l) (A l) (T.candidate l)
      (T.reference_pos l) (T.candidate_sum l)
  have hkl (l : ℕ) :
      let G := gibbsDist β (T.reference l) (A l)
      0 ≤ finiteKL (T.candidate l) G ∧
        (finiteKL (T.candidate l) G = 0 ↔ T.candidate l = G) := by
    letI := hnonempty l
    have hw (x : X l) : 0 < T.reference l x * Real.exp (-β * A l x) :=
      mul_pos (T.reference_pos l x) (Real.exp_pos _)
    exact ⟨finiteKL_nonneg _ _ (T.candidate_nonneg l) (gibbsLaw_pos _ hw)
      (T.candidate_sum l) (gibbsLaw_sum _ hw),
      finiteKL_eq_zero_iff _ _ (T.candidate_nonneg l) (gibbsLaw_pos _ hw)
        (T.candidate_sum l) (gibbsLaw_sum _ hw)⟩
  have ht := multiscale_free_energy_telescoping X T hβ A hA L
  rw [hf 0, hf L, tower_partition_invariant X T hβ A hA L] at ht
  have hgap (l : ℕ) := (condGap_nonneg_and_eq_zero (T.map l) hβ
    (T.reference l) (A l) (T.candidate l) (T.reference_pos l)
    (T.candidate_nonneg l) (T.surjective l)).1
  have hsum := Finset.sum_nonneg (s := Finset.range L) (fun l _ => hgap l)
  have hβ' : 0 < 1/β := by positivity
  rw [← (hkl 0).2, ← (hkl L).2]
  constructor
  · intro h
    have hp := mul_nonneg hβ'.le (hkl L).1
    have hzero : (∑ l ∈ Finset.range L,
        condGap (T.map l) β (T.reference l) (A l) (T.candidate l)) = 0 := by
      rw [h, mul_zero] at ht
      linarith
    refine ⟨?_, fun l hl => ?_⟩
    · rw [h, mul_zero, hzero, add_zero] at ht
      have hh : (1/β) * finiteKL (T.candidate L) (gibbsDist β (T.reference L) (A L)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hh).resolve_left hβ'.ne'
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hgap l)).mp hzero l
        (Finset.mem_range.mpr hl)
  · rintro ⟨h, hg⟩
    have hzero : (∑ l ∈ Finset.range L,
        condGap (T.map l) β (T.reference l) (A l) (T.candidate l)) = 0 :=
      Finset.sum_eq_zero fun l hl => hg l (Finset.mem_range.mp hl)
    rw [h, mul_zero, hzero, add_zero] at ht
    have hh : (1/β) * finiteKL (T.candidate 0) (gibbsDist β (T.reference 0) (A 0)) = 0 := by
      linarith
    exact (mul_eq_zero.mp hh).resolve_left hβ'.ne'

private theorem freeEnergy_action_error {Z : Type*} [Fintype Z]
    (β : ℝ) (μ A B q : Z → ℝ) (hq : ∀ z, 0 ≤ q z) (hqsum : ∑ z, q z = 1)
    {e : ℝ} (he : ∀ z, |A z - B z| ≤ e) :
    |freeEnergy β μ A q - freeEnergy β μ B q| ≤ e := by
  have heq : freeEnergy β μ A q - freeEnergy β μ B q =
      ∑ z, q z * (A z - B z) := by
    simp [freeEnergy, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ z, |q z * (A z - B z)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, q z * e := Finset.sum_le_sum fun z _ => by
      rw [abs_mul, abs_of_nonneg (hq z)]
      exact mul_le_mul_of_nonneg_left (he z) (hq z)
    _ = e := by rw [← Finset.sum_mul, hqsum, one_mul]

theorem multiscale_error_accumulation_bound (T R : FiniteTower X)
    (hm : T.map = R.map) (hμ : T.reference = R.reference)
    {β : ℝ} (hβ : 0 < β) (A : ∀ l, X l → ℝ) (e η : ℕ → ℝ) (L : ℕ)
    (he : ∀ l < L, ∀ y, |A (l+1) y -
      coarseAction (T.map l) β (T.reference l) (A l) y| ≤ e l)
    (hη : ∀ l < L, condGap (T.map l) β (T.reference l) (A l) (T.candidate l) ≤ η l)
    (htop : freeEnergy β (T.reference L) (A L) (T.candidate L) ≤
      freeEnergy β (R.reference L) (A L) (R.candidate L)) :
    freeEnergy β (T.reference 0) (A 0) (T.candidate 0) -
      freeEnergy β (R.reference 0) (A 0) (R.candidate 0) ≤
      2 * (∑ l ∈ Finset.range L, e l) + ∑ l ∈ Finset.range L, η l := by
  let F (S : FiniteTower X) (l : ℕ) :=
    freeEnergy β (S.reference l) (A l) (S.candidate l)
  have step (S : FiniteTower X) (hs : S.map = T.map) (hr : S.reference = T.reference)
      (l : ℕ) (hl : l < L) :
      |F S l - F S (l+1) -
        condGap (S.map l) β (S.reference l) (A l) (S.candidate l)| ≤ e l := by
    have hd := one_step_free_energy_decomposition (S.map l) hβ
      (S.reference l) (A l) (S.candidate l) (S.reference_pos l)
      (S.candidate_nonneg l) (S.surjective l)
    rw [← S.reference_next, ← S.candidate_next] at hd
    have hf := freeEnergy_action_error β (S.reference (l+1))
      (A (l+1)) (coarseAction (S.map l) β (S.reference l) (A l)) (S.candidate (l+1))
      (S.candidate_nonneg (l+1)) (S.candidate_sum (l+1)) (by rw [hs, hr]; exact he l hl)
    dsimp only [F]
    rw [hd, show ∀ a b c : ℝ, a + c - b - c = -(b-a) by intros; ring, abs_neg]
    exact hf
  have htel (n : ℕ) (hn : n ≤ L) :
      F T 0 - F R 0 ≤ F T n - F R n +
        (2 * (∑ l ∈ Finset.range n, e l) + ∑ l ∈ Finset.range n, η l) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := (abs_le.mp (step T rfl rfl n (by omega))).2
      have hr := (abs_le.mp (step R hm.symm hμ.symm n (by omega))).1
      have hg := (condGap_nonneg_and_eq_zero (R.map n) hβ
        (R.reference n) (A n) (R.candidate n) (R.reference_pos n)
        (R.candidate_nonneg n) (R.surjective n)).1
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [ih (by omega), hη n (by omega)]
  change F T L ≤ F R L at htop
  change F T 0 - F R 0 ≤ _
  linarith [htel L le_rfl]

end Towers

section Counterexamples

private def fourAction (x : Fin 2 × Fin 2) : ℝ :=
  if x.1 = 0 then 1 else if x.2 = 0 then 0 else 10

private def fourReference (_ : Fin 2 × Fin 2) : ℝ := 1/4

private theorem fourFiber_sum (f : Fin 2 × Fin 2 → ℝ) (y : Fin 2) :
    (∑ x : {x : Fin 2 × Fin 2 // x.1 = y}, f x) = f (y, 0) + f (y, 1) := by
  let e : {x : Fin 2 × Fin 2 // x.1 = y} ≃ Fin 2 :=
    { toFun := fun x => x.val.2
      invFun := fun j => ⟨(y, j), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext x.property.symm rfl)
      right_inv := fun _ => rfl }
  rw [← e.symm.sum_comp (fun x : {x : Fin 2 × Fin 2 // x.1 = y} => f x)]
  exact Fin.sum_univ_two _

private def fourMean (y : Fin 2) :=
  ∑ x : {x : Fin 2 × Fin 2 // x.1 = y}, condDist Prod.fst fourReference y x * fourAction x

private theorem fourReference_marginal (y : Fin 2) :
    pushforward Prod.fst fourReference y = 1/2 := by
  unfold pushforward
  rw [fourFiber_sum]
  norm_num [fourReference]

theorem myopic_mean_field_greedy_fails_counterexample :
    fourMean 0 = 1 ∧ fourMean 1 = 5 ∧
    coarseAction Prod.fst 1 fourReference fourAction 0 = 1 ∧
    coarseAction Prod.fst 1 fourReference fourAction 1 =
      -Real.log ((1 + Real.exp (-10)) / 2) ∧
    coarseAction Prod.fst 1 fourReference fourAction 1 <
      coarseAction Prod.fst 1 fourReference fourAction 0 := by
  have hm (y : Fin 2) : fourMean y = fourAction (y, 0)/2 + fourAction (y, 1)/2 := by
    simp only [fourMean, condDist, fourReference_marginal]
    rw [fourFiber_sum (fun x => fourReference x / (1/2) * fourAction x) y]
    norm_num [fourReference]
    ring
  have he (y : Fin 2) : fiberPartition Prod.fst 1 fourReference fourAction y =
      (Real.exp (-fourAction (y,0)) + Real.exp (-fourAction (y,1))) / 2 := by
    simp only [fiberPartition, condDist, fourReference_marginal, neg_mul, one_mul]
    rw [fourFiber_sum (fun x => fourReference x / (1/2) * Real.exp (-fourAction x)) y]
    norm_num [fourReference]
    ring
  have h0 : coarseAction Prod.fst 1 fourReference fourAction 0 = 1 := by
    rw [coarseAction, he]
    change -(1/1) * Real.log ((Real.exp (-1) + Real.exp (-1))/2) = 1
    rw [show (Real.exp (-1) + Real.exp (-1))/2 = Real.exp (-1) by ring, Real.log_exp]
    norm_num
  have h1 : coarseAction Prod.fst 1 fourReference fourAction 1 =
      -Real.log ((1 + Real.exp (-10))/2) := by
    rw [coarseAction, he]
    norm_num [fourAction]
  refine ⟨by norm_num [hm, fourAction], by norm_num [hm, fourAction], h0, h1, ?_⟩
  rw [h0, h1]
  have hex : Real.exp (-1) < (1 + Real.exp (-10))/2 := by
    have h := Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)
    have hh : Real.exp (-1) < 1/2 := by
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith [Real.exp_pos (-10)]
  have hh := Real.strictMonoOn_log (show Real.exp (-1) ∈ Ioi 0 from Real.exp_pos _)
    (show (1 + Real.exp (-10))/2 ∈ Ioi 0 from
      div_pos (add_pos zero_lt_one (Real.exp_pos (-10))) (by norm_num))
    hex
  rw [Real.log_exp] at hh
  linarith

/-- The myopic coarse choice forces the fine law onto the worse fiber.
Its best conditional free energy strictly exceeds the unrestricted optimum. -/
theorem myopic_mean_field_greedy_strict_loss (q : Fin 2 × Fin 2 → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hqs : ∑ x, q x = 1)
    (hmyopic : pushforward Prod.fst q 1 = 0) :
    freeEnergy 1 fourReference fourAction (gibbsDist 1 fourReference fourAction) <
      freeEnergy 1 fourReference fourAction q := by
  have hp (x : Fin 2 × Fin 2) : 0 < fourReference x := by norm_num [fourReference]
  have hne : q ≠ gibbsDist 1 fourReference fourAction := by
    intro he
    rw [he] at hmyopic
    letI : Nonempty {x : Fin 2 × Fin 2 // x.1 = 1} := ⟨⟨(1,0), rfl⟩⟩
    have hG := pushforward_pos Prod.fst (gibbsDist 1 fourReference fourAction)
      (gibbsLaw_pos _ (fun x => mul_pos (hp x) (Real.exp_pos _))) 1
    linarith
  obtain ⟨hle, heq⟩ := gibbs_variational_unique_minimizer
    (by norm_num : (0:ℝ) < 1) fourReference fourAction q hp hq hqs
  exact lt_of_le_of_ne hle (Ne.symm (fun h => hne (heq.mp h)))

private def binaryEncoder (i : Fin 2) (x : Fin 2 × Fin 2) : Fin 2 :=
  if i = 0 then x.1 else x.2

private def binaryAccuracy (i stage : Fin 2) (decode : Fin 2 → Fin 2) : ℕ :=
  ∑ x : Fin 2 × Fin 2, if decode (binaryEncoder i x) = binaryEncoder stage x then 1 else 0

/-- The channel transmits one bit. The two stages predict different coordinates
of a uniform pair, with terminal accuracy as the global objective. -/
theorem greedy_coarse_graining_map_fails_counterexample :
    binaryAccuracy 0 0 id = 4 ∧
    (∀ decode, binaryAccuracy 1 0 decode = 2) ∧
    (∀ decode, binaryAccuracy 0 1 decode = 2) ∧
    binaryAccuracy 1 1 id = 4 ∧
    (∀ i decode, binaryAccuracy i 1 decode ≤ binaryAccuracy 1 1 id) := by
  have hcross (a : Fin 2) : (if a = 0 then (1:ℕ) else 0) +
      (if a = 1 then 1 else 0) = 1 := by
    fin_cases a <;> decide
  have h₁ (decode : Fin 2 → Fin 2) : binaryAccuracy 1 0 decode = 2 := by
    unfold binaryAccuracy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [binaryEncoder, Fin.sum_univ_two, hcross]
  have h₂ (decode : Fin 2 → Fin 2) : binaryAccuracy 0 1 decode = 2 := by
    unfold binaryAccuracy
    rw [Fintype.sum_prod_type]
    simp only [binaryEncoder, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0),
      if_true, Fin.sum_univ_two, hcross]
  have hr : binaryAccuracy 1 1 id = 4 := by
    simp [binaryAccuracy]
  refine ⟨by simp [binaryAccuracy], h₁, h₂, hr, fun i decode => ?_⟩
  rw [hr]
  calc
    _ ≤ ∑ _x : Fin 2 × Fin 2, (1 : ℕ) :=
      Finset.sum_le_sum fun x _ => by split_ifs <;> omega
    _ = 4 := by simp

end Counterexamples

/-- Shift equivariance in generator coordinates, stated for all binary weights. -/
def GeneratorShiftEquivariant (φ : ℝ → ℝ) : Prop :=
  ∀ a b z c u v : ℝ, 0 ≤ u → 0 ≤ v → u+v = 1 →
    u * φ a + v * φ b = φ z → u * φ (a+c) + v * φ (b+c) = φ (z+c)

theorem shift_equivariant_associative_uniqueness (φ : ℝ → ℝ)
    (hmono : StrictMono φ ∨ StrictAnti φ)
    (h₁ : Differentiable ℝ φ) (h₂ : Differentiable ℝ (deriv φ))
    (hshift : GeneratorShiftEquivariant φ) :
    ∃ β : ℝ, (∀ x, deriv φ x = deriv φ 0 * Real.exp (-β*x)) ∧
      (∀ {I : Type} [Fintype I] (p a : I → ℝ) (z : ℝ),
        (∑ i, p i = 1) →
        (∑ i, p i * φ (a i)) = φ z →
        z = if β = 0 then ∑ i, p i * a i else
          -(1/β) * Real.log (∑ i, p i * Real.exp (-β*a i))) := by
  have hinj := hmono.elim StrictMono.injective StrictAnti.injective
  have hsec (a z b c : ℝ) (haz : a ≤ z) (hzb : z ≤ b) :
      (φ (z+c) - φ (a+c)) * (φ b - φ a) =
        (φ z - φ a) * (φ (b+c) - φ (a+c)) := by
    have hm : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ u*φ a + v*φ b = φ z := by
      rcases hmono with hm | hm
      · exact (Convex.mem_Icc (hm.monotone (haz.trans hzb))).mp
          ⟨hm.monotone haz, hm.monotone hzb⟩
      · obtain ⟨v,u,hv,hu,hs,he⟩ := (Convex.mem_Icc (hm.antitone (haz.trans hzb))).mp
          ⟨hm.antitone hzb, hm.antitone haz⟩
        exact ⟨u,v,hu,hv,by linarith, by linarith⟩
    obtain ⟨u,v,hu,hv,hs,he⟩ := hm
    have ht := hshift a b z c u v hu hv hs he
    have hbase : φ z - φ a = v * (φ b - φ a) := by
      linear_combination -he + φ a * hs
    have htrans : φ (z+c) - φ (a+c) = v * (φ (b+c) - φ (a+c)) := by
      linear_combination -ht + φ (a+c) * hs
    rw [hbase, htrans]
    ring
  let B := φ 1 - φ 0
  have hB : B ≠ 0 := sub_ne_zero.mpr (hinj.ne one_ne_zero)
  let C (c : ℝ) := (φ (1+c) - φ c) / B
  have htrans (x c : ℝ) : φ (x+c) = φ c + C c * (φ x - φ 0) := by
    have hcross : (φ (x+c) - φ c) * B = (φ x - φ 0) * (φ (1+c) - φ c) := by
      rcases le_or_gt 0 x with hx | hx
      · rcases le_or_gt x 1 with hx' | hx'
        · simpa [B] using hsec 0 x 1 c hx hx'
        · have hh := hsec 0 1 x c zero_le_one hx'.le
          dsimp [B]
          simp only [zero_add] at hh
          linear_combination -hh
      · have hh := hsec x 0 1 c hx.le zero_le_one
        dsimp [B]
        simp only [zero_add] at hh
        linear_combination -hh
    dsimp only [C]
    field_simp [hB]
    linear_combination hcross
  have hder (x c : ℝ) : deriv φ (x+c) = C c * deriv φ x := by
    have h := (h₁ (x+c)).hasDerivAt.comp x ((hasDerivAt_id x).add_const c)
    have k := (((h₁ x).hasDerivAt.sub_const (φ 0)).const_mul (C c)).const_add (φ c)
    have hh : HasDerivAt (fun t => φ (t+c)) (C c * deriv φ x) x := by
      exact k.congr_of_eventuallyEq (Eventually.of_forall fun t => htrans t c)
    simpa using h.unique hh
  have hd₀ : deriv φ 0 ≠ 0 := by
    intro he
    have hz (x : ℝ) : deriv φ x = 0 := by simpa [he] using hder 0 x
    exact one_ne_zero (hinj (is_const_of_deriv_eq_zero h₁ hz 1 0))
  let b := deriv (deriv φ) 0 / deriv φ 0
  have hode (c : ℝ) : deriv (deriv φ) c = b * deriv φ c := by
    have h := (h₂ (0+c)).hasDerivAt.comp (0:ℝ) ((hasDerivAt_id 0).add_const c)
    have k := (h₂ 0).hasDerivAt.const_mul (C c)
    have hk : HasDerivAt (fun t => deriv φ (t+c)) (C c * deriv (deriv φ) 0) 0 :=
      k.congr_of_eventuallyEq (Eventually.of_forall fun t => hder t c)
    have he : deriv (deriv φ) c = C c * deriv (deriv φ) 0 := by simpa using h.unique hk
    have hc : deriv φ c = C c * deriv φ 0 := by simpa using hder 0 c
    rw [he, hc]
    dsimp [b]
    field_simp
    ring
  let g (x : ℝ) := deriv φ x * Real.exp (-b*x)
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    convert ((h₂ x).hasDerivAt.mul (((hasDerivAt_id x).const_mul (-b)).exp)) using 1
    rw [hode]
    ring
  have hgconst (x : ℝ) : g x = deriv φ 0 := by
    have he := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
      (fun x => (hg x).deriv) x 0
    simpa [g] using he
  have hex (x : ℝ) : deriv φ x = deriv φ 0 * Real.exp (b*x) := by
    have hh := hgconst x
    dsimp [g] at hh
    rw [neg_mul, Real.exp_neg] at hh
    exact (div_eq_iff (Real.exp_pos _).ne').mp (by simpa [div_eq_mul_inv] using hh)
  refine ⟨-b, fun x => by simpa using hex x, ?_⟩
  intro I inst p a z hp hz
  by_cases hb : b = 0
  · have hdiff (x : ℝ) : HasDerivAt (fun x => φ x - deriv φ 0 * x) 0 x := by
      convert (h₁ x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv φ 0)) using 1
      rw [hex x, hb]
      simp
    have hlin (x : ℝ) : φ x = φ 0 + deriv φ 0 * x := by
      have he := is_const_of_deriv_eq_zero (fun x => (hdiff x).differentiableAt)
        (fun x => (hdiff x).deriv) x 0
      simpa [sub_eq_iff_eq_add] using he
    rw [show (∑ i, p i * φ (a i)) = ∑ i, p i * (φ 0 + deriv φ 0 * a i) from
      Finset.sum_congr rfl (fun i _ => congrArg (p i * ·) (hlin (a i))), hlin z] at hz
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      mul_left_comm _ (deriv φ 0), ← Finset.mul_sum, hp, one_mul] at hz
    have hh : deriv φ 0 * (∑ i, p i * a i) = deriv φ 0 * z := by linarith
    simpa [hb] using (mul_left_cancel₀ hd₀ hh).symm
  · let C := deriv φ 0 / b
    have hC : C ≠ 0 := div_ne_zero hd₀ hb
    have hdiff (x : ℝ) : HasDerivAt (fun x => φ x - C * Real.exp (b*x)) 0 x := by
      convert (h₁ x).hasDerivAt.sub
        (((hasDerivAt_id x).const_mul b).exp.const_mul C) using 1
      rw [hex]
      dsimp [C]
      field_simp
      ring
    have hform (x : ℝ) : φ x = (φ 0 - C) + C * Real.exp (b*x) := by
      have he := is_const_of_deriv_eq_zero (fun x => (hdiff x).differentiableAt)
        (fun x => (hdiff x).deriv) x 0
      simp only [mul_zero, Real.exp_zero, mul_one] at he
      linarith
    rw [show (∑ i, p i * φ (a i)) = ∑ i, p i * ((φ 0-C) + C * Real.exp (b*a i)) from
      Finset.sum_congr rfl (fun i _ => congrArg (p i * ·) (hform (a i))), hform z] at hz
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      mul_left_comm _ C, ← Finset.mul_sum, hp, one_mul] at hz
    have hh : C * (∑ i, p i * Real.exp (b*a i)) = C * Real.exp (b*z) := by linarith
    have he := mul_left_cancel₀ hC hh
    rw [if_neg (neg_ne_zero.mpr hb), neg_neg, he, Real.log_exp]
    field_simp


end

end TongWorld.MultiscaleVariationalRG
