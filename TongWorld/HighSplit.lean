import TongWorld.ResidueModes

/-! # A signed split of one top coefficient into two shorter ones -/

namespace TongWorld.ArithmeticCuts

variable {n R l : ℕ}

private def cutReverse (hR : R < n) (a : ℕ) (ha : a ≤ R) (x : Fin n) : Fin n :=
  ⟨if x.val < a then a-1-x.val else R, by split <;> omega⟩

private theorem cut_reverse (hr : 0 < R) (hR : R < n) (a b t : ℕ)
    (ha : a ≤ R) (hb : b ≤ R) (ht : 0 < t) (hs : a+2*b = t+R+1)
    (i j k : Fin n) :
    topSum (R-1) (cutReverse hR a ha i) (cutReverse hR b hb j) (cutReverse hR b hb k) =
      if i.val < a ∧ j.val < b ∧ k.val < b ∧ i.val+j.val+k.val=t-1 then 1 else 0 := by
  simp only [topSum,cutReverse]
  apply if_congr _ rfl rfl
  split_ifs <;> omega

/-- Translate the high indices down by the deficit. Omitting a band in
the first input makes the extra low part another reversed restriction. -/
private def cutTranslate (hl : l < n) (a c : ℕ) (x : Fin n) : Fin n :=
  ⟨if a ≤ x.val then x.val-(n-l) else if x.val < c then x.val else l, by split_ifs <;> omega⟩

private theorem cut_translate (hp : 0 < l) (hl : l < n) (a b : ℕ)
    (hδ : n-l ≤ a) (ha : n-l ≤ b) (hab : n+(n-l) ≤ a+b) (hb : n+(n-l) ≤ b+b)
    (i j k : Fin n) :
    topSum (l-1) (cutTranslate hl a (a-(n-l)) i) (cutTranslate hl b b j)
      (cutTranslate hl b b k) =
      if (i.val+j.val+k.val=n-1 ∧ (a ≤ i.val ∨ b ≤ j.val ∨ b ≤ k.val)) ∨
        (i.val < a-(n-l) ∧ j.val < b ∧ k.val < b ∧ i.val+j.val+k.val=l-1)
      then 1 else 0 := by
  simp only [topSum,cutTranslate]
  apply if_congr _ rfl rfl
  split_ifs <;> omega

/-- The signed correction uses a second evaluation on the first input
only. The longer coefficient is pulled back by three index maps. -/
theorem high_split_indices (hr : 0 < R) (hR : R ≤ l) (hl : l < n)
    (hs : 4*n ≤ 2*R+3*l+2) :
    ∃ f f' g u v : Fin n → Fin n, ∀ i j k,
      (topSum (R-1) (f i) (g j) (g k) - topSum (R-1) (f' i) (g j) (g k)) +
        topSum (l-1) (u i) (v j) (v k) = topSum (n-1) i j k := by
  let a := n-R-1+2*(n-l)
  let b := R+1-(n-l)
  have h₁ : a ≤ R := by unfold a; omega
  have h₂ : b ≤ R := by unfold b; omega
  have h₃ : a+2*b = n+R+1 := by unfold a b; omega
  have h₄ : a-(n-l)+2*b = l+R+1 := by unfold a b; omega
  have h₅ : n+(n-l) ≤ a+b := by unfold a b; omega
  have h₆ : n+(n-l) ≤ b+b := by unfold b; omega
  have hRn : R < n := by omega
  refine ⟨cutReverse hRn a h₁, cutReverse hRn (a-(n-l)) (by omega),
    cutReverse hRn b h₂, cutTranslate hl a (a-(n-l)), cutTranslate hl b b, ?_⟩
  intro i j k
  rw [cut_reverse hr hRn a b n h₁ h₂ (by omega) h₃,
    cut_reverse hr hRn (a-(n-l)) b l (by omega) h₂ (by omega) h₄,
    cut_translate (by omega) hl a b (by omega) (by omega) h₅ h₆]
  unfold topSum
  split_ifs <;> omega

/-- Over the integers, one top coefficient splits into pullbacks of the
coefficients of orders R−1 and l−1. The same maps work at every modulus. -/
theorem high_split (hr : 0 < R) (hR : R ≤ l) (hl : l < n)
    (hs : 4*n ≤ 2*R+3*l+2) :
    ∃ A B C D E F : Fin n → Fin n → ℤ, ∀ i j k,
      modeChange (topSum (R-1)) A B C i j k + modeChange (topSum (l-1)) D E F i j k =
        topSum (n-1) i j k := by
  obtain ⟨f,f',g,u,v,h⟩ := high_split_indices hr hR hl hs
  let e (b : Fin n → Fin n) (x y : Fin n) : ℤ := if y=b x then 1 else 0
  refine ⟨e f - e f',e g,e g,e u,e v,e v,fun i j k => ?_⟩
  rw [← h]
  simp [modeChange,e,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_ite]

end TongWorld.ArithmeticCuts
