import TongWorld.CycleCRT
import TongWorld.RecurrenceTensor
import TongWorld.ResidueMaps

/-! # Joining a top coefficient and a recurrence at coprime moduli -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} {n p d R : ℕ}

private theorem high_sequence (hr : 0 < R) (hc : Nat.Coprime p d)
    (f : ℕ → ℤ)
    (hf : ∃ c : Fin R → ℤ, ∀ k, f (k+R) ≡ ∑ i, c i * f (k+i.val) [ZMOD (d:ℤ)]) :
    ∃ g : ℕ → ℤ, (∀ k, g k ≡ (if k=R-1 then 1 else 0) [ZMOD (p:ℤ)]) ∧
      (∀ k, g k ≡ f k [ZMOD (d:ℤ)]) ∧
      ∃ c : Fin R → ℤ, ∀ k, g (k+R) ≡ ∑ i, c i * g (k+i.val) [ZMOD ((p*d:ℕ):ℤ)] := by
  obtain ⟨x,hx⟩ := Int.mod_coprime hc
  obtain ⟨y,hy⟩ := Int.mod_coprime hc.symm
  let a (k : ℕ) : ℤ := if k=R-1 then 1 else 0
  let g (k : ℕ) := (d:ℤ)*y*a k + (p:ℤ)*x*f k
  have hg (k) : g k ≡ a k [ZMOD (p:ℤ)] := by
    have h : (p:ℤ) ∣ (p:ℤ)*x*f k := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    simpa only [g,one_mul,add_zero] using (hy.mul_right (a k)).add h.modEq_zero_int
  have hg' (k) : g k ≡ f k [ZMOD (d:ℤ)] := by
    have h : (d:ℤ) ∣ (d:ℤ)*y*a k := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    simpa only [g,one_mul,zero_add] using h.modEq_zero_int.add (hx.mul_right (f k))
  refine ⟨g,hg,hg',cycle_crt hc g ?_ ?_⟩
  · refine ⟨fun _ => 0,fun k => ?_⟩
    simpa [a,show k+R ≠ R-1 by omega] using hg (k+R)
  · obtain ⟨c,hc'⟩ := hf
    refine ⟨c,fun k => ((hg' (k+R)).trans (hc' k)).trans ?_⟩
    rw [Int.modEq_iff_dvd,← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => ((hg' (k+i.val)).symm.mul_left _).dvd

/-- A top coefficient modulo p and the negative of a sequence modulo d
can use independent mode maps while sharing a single real CP lift. -/
theorem high_crt (hr : 0 < R) (hp : 0 < p) (hd : 0 < d) (hc : Nat.Coprime p d)
    (f : ℕ → ℤ)
    (hf : ∃ c : Fin R → ℤ, ∀ k, f (k+R) ≡ ∑ i, c i * f (k+i.val) [ZMOD (d:ℤ)])
    (A B C X Y Z : I → Fin n → ℤ) (T F : I → I → I → ℤ)
    (h₁ : ∀ i j k, (d:ℤ)*T i j k - F i j k ≡ modeChange (topSum (R-1)) A B C i j k
      [ZMOD (p:ℤ)])
    (h₂ : ∀ i j k, F i j k ≡
      modeChange (fun x y z => f (x.val+y.val+z.val)) X Y Z i j k [ZMOD (d:ℤ)]) :
    ResidueCP (p*d) R (fun i j k => (d:ℤ)*T i j k - F i j k) := by
  obtain ⟨g,hgp,hgd,c,hc'⟩ := high_sequence hr hc f hf
  let G (i j k : Fin n) := g (i.val+j.val+k.val)
  have hg : ResidueCP (p*d) R G :=
    recurrence_cp hr (Nat.mul_pos hp hd) c g hc' Fin.val Fin.val Fin.val
  refine residue_cp_modes_crt hc hg A B C (-X) Y Z _ ?_ ?_
  · intro i j k
    have h (x y z : Fin n) : topSum (R-1) x y z ≡ G x y z [ZMOD (p:ℤ)] :=
      (hgp _).symm
    exact (h₁ i j k).trans (mode_change_congr h (fun _ _ => .refl _) (fun _ _ => .refl _)
      (fun _ _ => .refl _) i j k)
  · intro i j k
    have h (x y z : Fin n) : f (x.val+y.val+z.val) ≡ G x y z [ZMOD (d:ℤ)] :=
      (hgd _).symm
    have hF := (h₂ i j k).trans (mode_change_congr h (fun _ _ => .refl _)
      (fun _ _ => .refl _) (fun _ _ => .refl _) i j k)
    have hT := (dvd_mul_right (d:ℤ) (T i j k)).modEq_zero_int
    simpa only [zero_sub,modeChange,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
      using hT.sub hF

end TongWorld.ArithmeticCuts
