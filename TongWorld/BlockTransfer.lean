import TongWorld.ResidueMaps

/-! # Two restrictions of a single family of integral tensors -/

namespace TongWorld.ArithmeticCuts

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J]

private def selectRows (X : K → I → ℤ) (f : I → J) (x : K) (j : J) : ℤ :=
  ∑ i, X x i * (if j = f i then 1 else 0)

private theorem block_move (T : J → J → J → ℤ) (X Y Z : K → I → ℤ)
    (f g h : I → J) :
    modeChange T (selectRows X f) (selectRows Y g) (selectRows Z h) =
    modeChange (fun i j k => T (f i) (g j) (h k)) X Y Z := by
  let D (a : I → J) (i : I) (x : J) : ℤ := if x = a i then 1 else 0
  have e : modeChange T (D f) (D g) (D h) = fun i j k => T (f i) (g j) (h k) := by
    funext i j k
    simp [modeChange,D,ite_mul,mul_ite]
  rw [← e,mode_change_comp]
  rfl

private theorem block_mod {m : ℤ} {U V : I → I → I → ℤ}
    (hu : ∀ i j k, U i j k ≡ V i j k [ZMOD m]) (A B C : K → I → ℤ) (x y z : K) :
    modeChange U A B C x y z ≡ modeChange V A B C x y z [ZMOD m] :=
  mode_change_congr hu (fun _ _ => .refl _) (fun _ _ => .refl _) (fun _ _ => .refl _) x y z

/-- The first restriction realizes the complement of the error modulo m.
The second realizes the error modulo d. Each restriction can select
different source coordinates in the three modes. -/
theorem block_transfer {m d R : ℕ} (hc : Nat.Coprime m d) (hd : d ≡ 1 [MOD m])
    (T : J → J → J → ℤ) (hT : ResidueCP (m*d) R T)
    (H B : I → I → I → ℤ) (X Y Z : K → I → ℤ) (D : K → K → K → ℤ)
    (ht : ∀ i j k, modeChange H X Y Z i j k ≡ D i j k [ZMOD (m:ℤ)])
    (lo : ∃ f g h : I → J, ∀ i j k, T (f i) (g j) (h k) ≡ B i j k [ZMOD (m:ℤ)])
    (hi : ∃ f g h : I → J, ∀ i j k, T (f i) (g j) (h k) ≡ H i j k - B i j k [ZMOD (d:ℤ)]) :
    ResidueCP (m*d) R (fun i j k => (d:ℤ)*D i j k -
      modeChange (fun x y z => H x y z - B x y z) X Y Z i j k) := by
  obtain ⟨l₁,l₂,l₃,hl⟩ := lo
  obtain ⟨f,g,h,hh⟩ := hi
  refine residue_cp_modes_crt hc hT (selectRows X l₁) (selectRows Y l₂) (selectRows Z l₃)
    (selectRows (-X) f) (selectRows Y g) (selectRows Z h) _ ?_ ?_
  · rw [block_move]
    intro i j k
    have hd' : (d:ℤ) ≡ 1 [ZMOD (m:ℤ)] := by simpa using Int.natCast_modEq_iff.mpr hd
    have hu := hd'.mul (ht i j k).symm
    rw [one_mul] at hu
    refine (hu.sub (Int.ModEq.refl _)).trans (Int.ModEq.trans ?_
      (block_mod hl X Y Z i j k).symm)
    simp only [modeChange,mul_sub,Finset.sum_sub_distrib,sub_sub_cancel,Int.ModEq.refl]
  · rw [block_move]
    intro i j k
    have hu := (dvd_mul_right (d:ℤ) (D i j k)).modEq_zero_int
    refine (hu.sub (Int.ModEq.refl _)).trans (Int.ModEq.trans ?_
      (block_mod hh (-X) Y Z i j k).symm)
    simp only [modeChange,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,zero_sub,Int.ModEq.refl]

end TongWorld.ArithmeticCuts
