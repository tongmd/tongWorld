import TongWorld.HighSplit
import TongWorld.HighCRT
import TongWorld.ResidueBinomial

/-! # A lift on a prime-power cycle from a split and a short recurrence -/

namespace TongWorld.ArithmeticCuts

variable {n p e R l d : ℕ}

/-- After the binomial coordinate change, the two images add up to the
addition table modulo p. The six matrices are independent of the grid. -/
theorem high_power_split [NeZero n] (hp : p.Prime) (hn : n = p^e)
    (hr : 0 < R) (hR : R ≤ l) (hl : l < n) (hs : 4*n ≤ 2*R+3*l+2) :
    ∃ A B C X Y Z : ZMod n → Fin n → ℤ, ∀ i j k,
      modeChange (topSum (R-1)) A B C i j k + modeChange (topSum (l-1)) X Y Z i j k ≡
        (if i+j=k then 1 else 0) [ZMOD (p:ℤ)] := by
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega,pow_zero] at hn
    omega
  obtain ⟨U,V,W,h⟩ := residue_power_binomial hp he hn
  obtain ⟨A,B,C,X,Y,Z,h'⟩ := high_split hr hR hl hs
  have heq : modeChange (modeChange (topSum (R-1)) A B C) U V W +
      modeChange (modeChange (topSum (l-1)) X Y Z) U V W = modeChange (topSum (n-1)) U V W := by
    funext i j k
    simp only [Pi.add_apply,modeChange,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_add,← h' x y z]
    rfl
  rw [mode_change_comp,mode_change_comp] at heq
  rw [← heq] at h
  simp only [Pi.add_apply] at h
  exact ⟨_,_,_,_,_,_,h⟩

private theorem high_scale {I : Type*} (d : ℤ) (T : Fin n → Fin n → Fin n → ℤ)
    (A B C : I → Fin n → ℤ) (x y z : I) :
    modeChange (fun i j k => d*T i j k) A B C x y z = d*modeChange T A B C x y z ∧
    modeChange T (fun i j => d*A i j) B C x y z = d*modeChange T A B C x y z := by
  constructor
  all_goals
    simp only [modeChange,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring

/-- The longer coefficient is replaced by its rounded values. The short
one absorbs the scalar d in the first mode modulo p. -/
theorem high_power_lift (hr : 0 < R) (hp : 0 < p) (hd : 0 < d) (hc : Nat.Coprime p d)
    (A B C X Y Z : ZMod n → Fin n → ℤ)
    (hs : ∀ i j k, modeChange (topSum (R-1)) A B C i j k +
      modeChange (topSum (l-1)) X Y Z i j k ≡ (if i+j=k then 1 else 0) [ZMOD (p:ℤ)])
    (f : ℕ → ℤ) (hf : ∀ k, f k ≡ (if k=l-1 then (d:ℤ) else 0) [ZMOD (p:ℤ)])
    (hrec : ∃ c : Fin R → ℤ, ∀ k, f (k+R) ≡ ∑ i, c i * f (k+i.val) [ZMOD (d:ℤ)]) :
    ResidueCP (p*d) R (fun i j k => (d:ℤ)*(if i+j=k then 1 else 0) -
      modeChange (fun x y z => f (x.val+y.val+z.val)) X Y Z i j k) := by
  refine high_crt hr hp hd hc f hrec (fun i j => (d:ℤ)*A i j) B C X Y Z
    (fun i j k => if i+j=k then 1 else 0) _ ?_ (fun _ _ _ => .refl _)
  intro i j k
  have hf' (x y z : Fin n) : f (x.val+y.val+z.val) ≡ (d:ℤ)*topSum (l-1) x y z
      [ZMOD (p:ℤ)] := by
    simpa only [topSum,mul_ite,mul_one,mul_zero] using hf (x.val+y.val+z.val)
  have hF := mode_change_congr hf' (fun a b => Int.ModEq.refl (X a b))
    (fun a b => Int.ModEq.refl (Y a b)) (fun a b => Int.ModEq.refl (Z a b)) i j k
  rw [(high_scale d (topSum (l-1)) X Y Z i j k).1] at hF
  rw [(high_scale d (topSum (R-1)) A B C i j k).2]
  simpa only [mul_add,add_sub_cancel_right] using ((hs i j k).symm.mul_left (d:ℤ)).sub hF

end TongWorld.ArithmeticCuts
