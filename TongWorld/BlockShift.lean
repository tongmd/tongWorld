import TongWorld.RecurrenceTensor

/-! # A scaled lift of a top coefficient with tagged inputs -/

namespace TongWorld.ArithmeticCuts

/-- An untagged term has weight d and a singly tagged term has weight one. -/
def blockTop (R d : ℕ) (x y z : ℕ × ℕ) : ℤ :=
  if x.1+y.1+z.1 = R-1 then
    (if x.2+y.2+z.2 = 0 then (d:ℤ) else if x.2+y.2+z.2 = 1 then 1 else 0)
  else 0

/-- Multiplying each mode by an integer weight and dividing the tensor
by K loses only the corresponding factor in the lifting modulus. -/
private theorem block_rescale {I : Type*} {M K R : ℕ} {H T : I → I → I → ℤ}
    (hK : 0 < K) (s t u : I → ℤ) (hr : ResidueCP (M*K) R H)
    (he : ∀ x y z, s x * t y * u z * H x y z = (K:ℤ) * T x y z) :
    ResidueCP M R T := by
  obtain ⟨a,b,c,U,hU,hu⟩ := hr
  have h (x y z : I) : ∃ v : ℤ, s x * t y * u z * U x y z = (K:ℤ) * v ∧
      v ≡ T x y z [ZMOD (M:ℤ)] := by
    obtain ⟨q,hq⟩ := ((hu x y z).mul_left (s x * t y * u z)).dvd
    rw [he,Nat.cast_mul] at hq
    refine ⟨T x y z - (M:ℤ)*q,?_,Int.modEq_iff_dvd.mpr ⟨q,by ring⟩⟩
    linear_combination -hq
  choose V hV hmod using h
  refine ⟨fun l x => (s x:ℝ) * a l x / K,fun l y => (t y:ℝ) * b l y,
    fun l z => (u z:ℝ) * c l z,V,?_,hmod⟩
  intro x y z
  have hv := congrArg (Int.cast : ℤ → ℝ) (hV x y z)
  simp only [Int.cast_mul,Int.cast_natCast] at hv
  have hk : (K:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  rw [← hv,← hU,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

private def blockWeight (d : ℕ) (x : ℕ × ℕ) : ℤ := if x.2 = 0 then d else 1

private theorem block_weight {R d : ℕ} (x y z : ℕ × ℕ)
    (hs : x.1+y.1+z.1 = R-1 → x.2+y.2+z.2 ≤ 1) :
    blockWeight d x * blockWeight d y * blockWeight d z *
      (if x.1+y.1+z.1 = R-1 then (1:ℤ) else 0) =
    (↑(d^2:ℕ):ℤ) * blockTop R d x y z := by
  rw [Nat.cast_pow,blockTop]
  by_cases he : x.1+y.1+z.1 = R-1
  · rw [if_pos he,if_pos he,mul_one]
    have ht := hs he
    unfold blockWeight
    split_ifs <;> first | omega | ring
  · simp [he]

/-- A lift modulo M*d² permits the exact rescaling by 1/d², since a
triple contributing to the top coefficient has at least two untagged inputs. -/
theorem block_lift {I : Type*} {R d M : ℕ} (hR : 0 < R) (hd : 0 < d) (hM : 0 < M)
    (f g h : I → ℕ × ℕ) (_hf : ∀ i, (f i).2 ≤ 1) (_hg : ∀ i, (g i).2 ≤ 1)
    (_hh : ∀ i, (h i).2 ≤ 1)
    (hs : ∀ i j k, (f i).1 + (g j).1 + (h k).1 = R-1 →
      (f i).2 + (g j).2 + (h k).2 ≤ 1) :
    ResidueCP M R (fun i j k => blockTop R d (f i) (g j) (h k)) := by
  let F (k : ℕ) : ℤ := if k = R-1 then 1 else 0
  have hF : ∀ k, F (k+R) ≡ ∑ i : Fin R, (0:ℤ) * F (k+i.val) [ZMOD (↑(M*d^2:ℕ):ℤ)] := by
    intro k
    simp [F,show k+R ≠ R-1 by omega]
  exact block_rescale (pow_pos hd 2) (blockWeight d ∘ f) (blockWeight d ∘ g)
    (blockWeight d ∘ h) (recurrence_cp hR (Nat.mul_pos hM (pow_pos hd 2)) (fun _ => 0)
      F hF (fun i => (f i).1) (fun j => (g j).1) (fun k => (h k).1))
    (fun i j k => block_weight _ _ _ (hs i j k))

end TongWorld.ArithmeticCuts
