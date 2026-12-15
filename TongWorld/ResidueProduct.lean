import TongWorld.ResidueSpacing
import TongWorld.ResidueTensor
import TongWorld.RecurrenceTensor

/-! # Extending fixed-error lifts to coprime products of cyclic groups -/

namespace TongWorld.ArithmeticCuts

private theorem residue_pull {I J : Type*} {M R : ℕ} {A : I → I → I → ℤ}
    (h : ResidueCP M R A) (f : J → I) :
    ResidueCP M R (fun i j k => A (f i) (f j) (f k)) := by
  obtain ⟨a,b,c,U,hU,hu⟩ := h
  exact ⟨fun l i => a l (f i),fun l j => b l (f j),fun l k => c l (f k),
    fun i j k => U (f i) (f j) (f k),fun i j k => hU _ _ _,fun i j k => hu _ _ _⟩

private theorem residue_pad {I : Type*} {M R S : ℕ} {A : I → I → I → ℤ}
    (hle : R ≤ S) (h : ResidueCP M R A) : ResidueCP M S A := by
  have hzero : ResidueCP M (S-R) (fun _ _ _ : I => 0) :=
    ⟨0,0,0,0,fun _ _ _ => by simp,fun _ _ _ => .refl _⟩
  simpa only [Nat.add_sub_of_le hle,add_zero] using residue_cp_add h hzero

/-- Tensor a fixed error numerator on the first cycle with the exact
addition table on the second. The rank cost is a factor of v. -/
theorem residue_product_spacing {n m R u v M r w : ℕ} [NeZero n] [NeZero u] [NeZero v]
    (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hM : 0 < M)
    (he : n = u*v) (hc : Nat.Coprime u v) (hv : v*w ≤ R)
    (h : ∃ F : ZMod u → ZMod u → ZMod u → ℤ, ∀ d : ℕ, 0 < d → d ≡ 1 [MOD m] →
      ResidueCP (m*d) w (fun i j k => (d:ℤ)*(if i+j=k then 1 else 0) - F i j k)) :
    ClassGrowth n m R M r R := by
  subst n
  obtain ⟨F,hF⟩ := h
  let e := ZMod.chineseRemainder hc
  let f (i : ZMod (u*v)) := (e i).1
  let g (i : ZMod (u*v)) := (e i).2
  have hadd (i j k : ZMod (u*v)) :
      i+j=k ↔ f i + f j = f k ∧ g i + g j = g k := by
    rw [← e.injective.eq_iff,map_add,Prod.mk.injEq]
    rfl
  refine residue_spacing hm hr hR hM ⟨fun i j k =>
    (if g i + g j = g k then 1 else 0) * F (f i) (f j) (f k),fun d hd hmod => ?_⟩
  have hm' : 2 ≤ m*d := hm.trans (Nat.le_mul_of_pos_right m hd)
  convert residue_pad hv (residue_cp_mul (spike_cp hm' 1 g) (residue_pull (hF d hd hmod) f))
    using 1
  funext i j k
  by_cases hg : g i + g j = g k <;> simp [hadd i j k,hg]

end TongWorld.ArithmeticCuts
