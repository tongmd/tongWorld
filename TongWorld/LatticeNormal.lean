import TongWorld.LocalLatticeClock

/-!
# Normal form for a single integral lattice vector

Among all nonzero coordinates of all images under lattice automorphisms,
choose one of smallest absolute value. A simultaneous integral shear
reduces the other coordinates modulo it. Minimality forces each remainder
to vanish. A final swap puts the surviving coordinate on the chosen axis.
-/

namespace TongWorld.LocalLatticeClock

open scoped Classical
noncomputable section

variable {d : ℕ}

/-- Subtract a multiple of coordinate j from every other coordinate. -/
private def shear (j : Fin d) (q : Lattice d) (hq : q j = 0) : Lattice d ≃+ Lattice d where
  toFun x l := x l - x j * q l
  invFun x l := x l + x j * q l
  left_inv x := by funext l; simp [hq]
  right_inv x := by funext l; simp [hq]
  map_add' x y := by
    funext l
    simp only [Pi.add_apply]
    ring

/-- A lattice automorphism carries any vector to an integer multiple of
any specified coordinate vector, including when the original vector is zero. -/
theorem lattice_normal (i : Fin d) (x : Lattice d) :
    ∃ (e : Lattice d ≃+ Lattice d) (g : ℤ), e x = g • unitStep i := by
  by_cases hx : x = 0
  · exact ⟨AddEquiv.refl _, 0, by simp [hx]⟩
  have hP : ∃ n : ℕ, ∃ (e : Lattice d ≃+ Lattice d) (j : Fin d),
      e x j ≠ 0 ∧ (e x j).natAbs = n := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    exact ⟨(x j).natAbs, AddEquiv.refl _, j, hj, rfl⟩
  obtain ⟨e,j,hj,hmin⟩ := Nat.find_spec hP
  let q : Lattice d := fun l => if l = j then 0 else e x l / e x j
  let s := shear j q (by simp [q])
  have hs : s (e x) = e x j • unitStep j := by
    funext l
    by_cases hl : l = j
    · subst l
      simp [s, shear, q, unitStep, zsmul_eq_mul]
    have hr : s (e x) l = e x l % e x j := by
      change e x l - e x j * q l = _
      rw [Int.emod_def, show q l = e x l / e x j from if_neg hl]
    have hzero : s (e x) l = 0 := by
      by_contra hn
      have hle := Nat.find_min' hP (m := (s (e x) l).natAbs) ⟨e.trans s, l, hn, rfl⟩
      rw [hr] at hle
      have hpos := Int.emod_nonneg (e x l) hj
      have hlt := Int.emod_lt (e x l) hj
      omega
    simp [hzero, unitStep, hl]
  let a := AddEquiv.arrowCongr (Equiv.swap i j) (AddEquiv.refl ℤ)
  refine ⟨(e.trans s).trans a, e x j, ?_⟩
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hs, map_zsmul]
  congr 1
  funext l
  change unitStep j ((Equiv.swap i j).symm l) = unitStep i l
  simp only [unitStep, Equiv.symm_apply_eq, Equiv.swap_apply_right]

/-- The surviving scalar retains exactly the common divisors of all the
original coordinates. This includes the divisibility test at k = 0. -/
theorem lattice_normal_dvd (i : Fin d) (x : Lattice d) (e : Lattice d ≃+ Lattice d)
    (g : ℤ) (he : e x = g • unitStep i) (k : ℕ) :
    ((k : ℤ) ∣ g) ↔ ∀ j, (k : ℤ) ∣ x j := by
  constructor
  · intro hg j
    have hx : x = g • e.symm (unitStep i) := by rw [← map_zsmul, ← he, e.symm_apply_apply]
    rw [hx, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    exact dvd_mul_of_dvd_left hg _
  · intro hd
    choose y hy using hd
    have hx : x = (k : ℤ) • y := by
      funext j
      simpa [zsmul_eq_mul] using hy j
    rw [hx, map_zsmul] at he
    exact ⟨e y i, by simpa [unitStep, zsmul_eq_mul] using congrFun he.symm i⟩

end
end TongWorld.LocalLatticeClock
