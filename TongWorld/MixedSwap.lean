import TongWorld.MixedRule

/-! # Exchange the last two modes in a mixed triangular minor

Each slot carries its own axis, so the same permutation acts on
both row and column slots. Their order stays unchanged.
-/

namespace TongWorld.ArithmeticCuts.TriCut

variable {n r : ℕ}

namespace MixedCert

private def flipSlot (x : Slot n) : Slot n := (Equiv.swap 1 2 x.1, x.2)

private theorem flipCoord (s : Fin 3 → Fin n) (x y : Slot n) (a : Fin 3) :
    mixedCoord (s ∘ Equiv.swap 1 2) (flipSlot x) (flipSlot y) a =
    mixedCoord s x y (Equiv.swap 1 2 a) := by
  simp only [mixedCoord,flipSlot,Equiv.swap_apply_eq_iff,Function.comp_apply]

theorem swap {a b c : ℕ} (h : MixedCert n r (a,b,c)) : MixedCert n r (a,c,b) := by
  obtain ⟨s,d,hd,ht⟩ := h
  let s' := s ∘ Equiv.swap 1 2
  have hc (x y : Slot n) (h : MixedFits (a,b,c) s x y) :
      MixedFits (a,c,b) s' (flipSlot x) (flipSlot y) := by
    simpa [MixedFits,s',flipCoord] using h.imp id Or.symm
  have hw (x y : Slot n) :
      mixedWeight s' (flipSlot x) (flipSlot y) = mixedWeight s x y := by
    simp [mixedWeight,s',flipCoord,add_right_comm]
    rfl
  refine ⟨s',fun i => (flipSlot (d i).1,flipSlot (d i).2),?_,?_⟩
  · intro i
    obtain ⟨hne,hf,hv⟩ := hd i
    exact ⟨fun e => hne ((Equiv.swap (1 : Fin 3) 2).injective e),hc _ _ hf,
      (congrArg Nat.succ (hw _ _)).trans hv⟩
  · intro i j hij
    rcases ht i j hij with he|⟨hf,hv⟩
    · exact .inl (congrArg (Equiv.swap (1 : Fin 3) 2) he)
    · exact .inr ⟨hc _ _ hf,hv.trans_eq (hw _ _).symm⟩

end MixedCert

end TongWorld.ArithmeticCuts.TriCut
