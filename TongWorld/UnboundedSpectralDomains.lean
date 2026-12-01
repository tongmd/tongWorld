import Mathlib

/-! # A resolvent criterion for genuine unbounded self-adjoint operators -/
namespace TongWorld
open scoped InnerProductSpace LinearPMap
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem formal_symmetric_diagonal_real (T : E →ₗ.[ℂ] E)
    (hs : T.IsFormalAdjoint T) (x : T.domain) :
    (⟪(x : E), T x⟫_ℂ).im = 0 := by
  have h₁ := congrArg Complex.im (hs x x)
  have h₂ := inner_im_symm (𝕜 := ℂ) (T x) (x : E)
  change (⟪T x, (x : E)⟫_ℂ).im = -(⟪(x : E), T x⟫_ℂ).im at h₂
  linarith

/-- Surjectivity of one imaginary resolvent already implies density of the
domain of a symmetric partial operator. -/
theorem symmetric_resolvent_dense (T : E →ₗ.[ℂ] E)
    (hs : T.IsFormalAdjoint T)
    (hplus : Function.Surjective (fun x : T.domain => T x + Complex.I • (x : E))) :
    Dense (T.domain : Set E) := by
  have ho : T.domainᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨x,hx⟩ := hplus z
    have hinner : ⟪(x : E), z⟫_ℂ = 0 :=
      (T.domain.mem_orthogonal z).mp hz x x.property
    rw [← hx, inner_add_right, inner_smul_right] at hinner
    have hi := congrArg Complex.im hinner
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
      Complex.zero_im] at hi
    have hre : (⟪(x : E), (x : E)⟫_ℂ).re = ‖(x : E)‖^2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (x : E)
    rw [formal_symmetric_diagonal_real T hs x, hre] at hi
    have hx0 : (x : E) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (x : E)])
    have hxx : x = 0 := Subtype.ext hx0
    subst x
    simpa using hx.symm
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← T.domain.orthogonal_orthogonal_eq_closure, ho, Submodule.bot_orthogonal_eq_top]

/-- Both imaginary resolvents being onto forces equality with the actual
Mathlib partial adjoint. No self-adjointness or dense-domain premise is used. -/
theorem selfAdjoint_of_symmetric_resolvents (T : E →ₗ.[ℂ] E)
    (hs : T.IsFormalAdjoint T)
    (hplus : Function.Surjective (fun x : T.domain => T x + Complex.I • (x : E)))
    (hminus : Function.Surjective (fun x : T.domain => T x - Complex.I • (x : E))) :
    IsSelfAdjoint T := by
  have hd := symmetric_resolvent_dense T hs hplus
  have hle : T ≤ T† := hs.le_adjoint hd
  have hadj := LinearPMap.adjoint_isFormalAdjoint hd
  have hdom : (T†).domain ≤ T.domain := by
    intro y hy
    let y' : (T†).domain := ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hminus (T† y' - Complex.I • y)
    have horth (v : T.domain) :
        ⟪T v + Complex.I • (v : E), y - (x : E)⟫_ℂ = 0 := by
      have he := congrArg (fun w : E => ⟪(v : E), w⟫_ℂ) hx
      simp only [inner_sub_right, inner_smul_right] at he
      rw [inner_add_left, inner_sub_right, inner_smul_left, inner_sub_right,
        hadj.symm v y', hs v x]
      simp only [Complex.conj_I]
      linear_combination -he
    obtain ⟨v,hv⟩ := hplus (y - (x : E))
    have hz := horth v
    dsimp only at hv
    rw [hv] at hz
    have hyx : y = (x : E) := sub_eq_zero.mp (inner_self_eq_zero.mp hz)
    simpa only [hyx] using x.property
  have heq : T.domain = (T†).domain := le_antisymm hle.1 hdom
  exact (LinearPMap.eq_of_le_of_domain_eq hle heq).symm

end
end TongWorld
