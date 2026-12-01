import TongWorld.UnboundedSpectralDomains

/-! # Unitary transport of partial Hamiltonians with their exact domains -/
namespace TongWorld
open scoped InnerProductSpace LinearPMap
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def transportPMap (U : E ≃ₗᵢ[ℂ] F) (H : F →ₗ.[ℂ] F) : E →ₗ.[ℂ] E where
  domain := H.domain.comap U.toLinearEquiv.toLinearMap
  toFun :=
    { toFun := fun x => U.symm (H ⟨U x.val,x.property⟩)
      map_add' := by
        intro x y
        simp only [Submodule.coe_add, map_add]
        change U.symm (H (⟨U x.val,x.property⟩+⟨U y.val,y.property⟩)) = _
        rw [LinearPMap.map_add, map_add]
      map_smul' := by
        intro c x
        simp only [Submodule.coe_smul, map_smul, RingHom.id_apply]
        change U.symm (H (c • (⟨U x.val,x.property⟩ : H.domain))) = _
        rw [LinearPMap.map_smul, map_smul] }

theorem transportPMap_symmetric (U : E ≃ₗᵢ[ℂ] F) (H : F →ₗ.[ℂ] F)
    (hs : H.IsFormalAdjoint H) :
    (transportPMap U H).IsFormalAdjoint (transportPMap U H) := by
  intro x y
  rw [← U.inner_map_map, ← U.inner_map_map (x : E)]
  change ⟪U (U.symm (H ⟨U x.val,x.property⟩)), U y.val⟫_ℂ =
    ⟪U x.val,U (U.symm (H ⟨U y.val,y.property⟩))⟫_ℂ
  simp only [U.apply_symm_apply]
  exact hs ⟨U x.val,x.property⟩ ⟨U y.val,y.property⟩

theorem transportPMap_shift_onto (U : E ≃ₗᵢ[ℂ] F) (H : F →ₗ.[ℂ] F) (c : ℂ)
    (ho : Function.Surjective (fun x : H.domain => H x+c • (x : F))) :
    Function.Surjective (fun x : (transportPMap U H).domain =>
      transportPMap U H x+c • (x : E)) := by
  intro y
  obtain ⟨x,hx⟩ := ho (U y)
  have hm : U.symm x.val ∈ (transportPMap U H).domain := by
    change U (U.symm x.val) ∈ H.domain
    simpa only [U.apply_symm_apply] using x.property
  refine ⟨⟨U.symm x.val,hm⟩, ?_⟩
  apply U.injective
  simp only [map_add, map_smul]
  change U (U.symm (H ⟨U (U.symm x.val),hm⟩)) + c • U (U.symm x.val) = U y
  simpa only [U.apply_symm_apply] using hx

theorem transportPMap_selfAdjoint_of_resolvents
    (U : E ≃ₗᵢ[ℂ] F) (H : F →ₗ.[ℂ] F) (hs : H.IsFormalAdjoint H)
    (hp : Function.Surjective (fun x : H.domain => H x+Complex.I • (x : F)))
    (hm : Function.Surjective (fun x : H.domain => H x-Complex.I • (x : F))) :
    IsSelfAdjoint (transportPMap U H) := by
  apply selfAdjoint_of_symmetric_resolvents _ (transportPMap_symmetric U H hs)
  · exact transportPMap_shift_onto U H Complex.I hp
  · simpa only [neg_smul, ← sub_eq_add_neg] using
      transportPMap_shift_onto U H (-Complex.I) (by simpa only [neg_smul, ← sub_eq_add_neg] using hm)

end
end TongWorld
