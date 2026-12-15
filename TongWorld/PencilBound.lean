import TongWorld.PencilOne
import TongWorld.PencilTrim

/-! # Removing the forced zero coordinates from the count -/

namespace TongWorld.ArithmeticCuts.Pencil
open Module

variable {n t R : ℕ} {K : Type*} [Field K] [Fintype K] {f : V n K}

/-- The order-one case uses complementary leading positions. At higher
orders the two targets each admit at least two redundant coordinates. -/
theorem bounded_pair (hr : 2 ≤ R) (hn : 3*R ≤ n+2)
    (X Y Z : Submodule K (V n K)) (hx : n ≤ finrank K X + R)
    (hy : n ≤ finrank K Y + R) (hz : n ≤ finrank K Z + R) (hf : AtOrder f t)
    (hx' : X ≤ tail n K t) (hy' : Y ≤ tail n K t) (hz' : Z ≤ tail n K t) :
    ∃ g ∈ X, Reaches Y f g t ∧ Reaches Z f g t := by
  by_cases h0 : t = 0
  · subst t
    have h (S : Submodule K (V n K)) : Reaches S f 0 0 := by
      intro z hz
      have he : z = 0 := funext fun i => hz i (by omega)
      exact ⟨0,by simp,by simp [he]⟩
    exact ⟨0,X.zero_mem,h Y,h Z⟩
  by_cases h1 : t = 1
  · subst t
    exact pair_one hr hn X Y Z hx hy hz hf hx' hy' hz'
  have ht : t ≤ n := by obtain ⟨i,rfl,_⟩ := hf.2; omega
  have htr : t ≤ R := by
    have h := Submodule.finrank_mono hx'
    rw [tail_rank K ht] at h
    omega
  have hd (S : Submodule K (V n K)) (hs : n ≤ finrank K S + R)
      (hs' : S ≤ tail n K t) : n+t ≤ finrank K ((trim S t).comap (prod f)) + R := by
    rw [trim_comap hf,preimage_rank,prod_range hf,inf_eq_right.mpr hs',prod_kernel hf,
      tail_rank K (Nat.sub_le n t)]
    omega
  obtain ⟨g,hg,hY,hZ⟩ := common_pair (d:=R-t) (by omega : 0 < R) X (trim Y t) (trim Z t)
    (by omega) (by rw [trim_rank ht Y hy']; omega) (by rw [trim_rank ht Z hz']; omega)
    hf (hd Y hy hy') (hd Z hz hz')
  exact ⟨g,hg,reaches_trim (by omega) hf (hx' hg) hY,reaches_trim (by omega) hf (hx' hg) hZ⟩

end TongWorld.ArithmeticCuts.Pencil
