import TongWorld.AxisMaps

/-! # A sharp criterion for splitting with two reverse axes

The constructive direction adapts HighSplit.lean, retaining the shapes
of the reverse maps in the conclusion and working directly over any field. -/

namespace TongWorld.ArithmeticCuts.TriCut

variable {n R l : ℕ} {K : Type*} [Field K]

private def topEntry (K : Type*) [Field K] (d : ℕ) (i j k : Fin n) : K :=
  if i.val+j.val+k.val+1=d then 1 else 0

private def revIndex (hR : R < n) (a : ℕ) (ha : a ≤ R) (x : Fin n) : Fin n :=
  ⟨if x.val < a then a-1-x.val else R, by split <;> omega⟩

private theorem rev_entry (hR : R < n) (a b t : ℕ)
    (ha : a ≤ R) (hb : b ≤ R) (hs : a+2*b = t+R+1) (i j k : Fin n) :
    topEntry K R (revIndex hR a ha i) (revIndex hR b hb j) (revIndex hR b hb k) =
      if i.val < a ∧ j.val < b ∧ k.val < b ∧ i.val+j.val+k.val+1=t then 1 else 0 := by
  simp only [topEntry,revIndex]
  apply if_congr _ rfl rfl
  split_ifs <;> omega

private def transIndex (hl : l < n) (a c : ℕ) (x : Fin n) : Fin n :=
  ⟨if a ≤ x.val then x.val-(n-l) else if x.val < c then x.val else l, by split_ifs <;> omega⟩

private theorem trans_entry (hl : l < n) (a b : ℕ)
    (hδ : n-l ≤ a) (ha : n-l ≤ b) (hab : n+(n-l) ≤ a+b) (hb : n+(n-l) ≤ b+b)
    (i j k : Fin n) :
    topEntry K l (transIndex hl a (a-(n-l)) i) (transIndex hl b b j)
      (transIndex hl b b k) =
      if (i.val+j.val+k.val+1=n ∧ (a ≤ i.val ∨ b ≤ j.val ∨ b ≤ k.val)) ∨
        (i.val < a-(n-l) ∧ j.val < b ∧ k.val < b ∧ i.val+j.val+k.val+1=l)
      then 1 else 0 := by
  simp only [topEntry,transIndex]
  apply if_congr _ rfl rfl
  split_ifs <;> omega

private def deltaRow (K : Type*) [Field K] (f : Fin n → Fin n) (i j : Fin n) : K :=
  if j=f i then 1 else 0

-- The sentinel R is not used by coeffImage. Set this column to zero
-- to make the reverse map vanish identically beyond its active rows.
private def shortRow (K : Type*) [Field K] (R : ℕ) (f : Fin n → Fin n) (i j : Fin n) : K :=
  if j.val < R then deltaRow K f i j else 0

private theorem short_coeff {X : Fin n → Fin n → K} (g : Fin n → Fin n) :
    coeffImage R X (shortRow K R g) (shortRow K R g) =
    coeffImage R X (deltaRow K g) (deltaRow K g) := by
  funext i j k
  unfold coeffImage
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  by_cases ht : x.val+y.val+z.val+1=R
  · simp only [shortRow,if_pos (show y.val<R by omega),if_pos (show z.val<R by omega)]
  simp [ht]

variable [NeZero n]

private theorem short_reverse (hR : R < n) (b : ℕ) (hb : b ≤ R) :
    ReverseRows b (shortRow K R (revIndex hR b hb)) := by
  constructor
  · intro i x hi
    unfold shortRow deltaRow
    have he : (revIndex hR b hb i).val = R := by simp [revIndex,not_lt_of_ge hi]
    split_ifs <;> first | rfl | omega
  intro x hx
  unfold shortRow deltaRow
  have he : (revIndex hR b hb 0).val = b-1 := by simp [revIndex,show 0<b by omega]
  split_ifs <;> first | rfl | omega

def TwoReverseSplit (K : Type*) [Field K] (n R l : ℕ) [NeZero n] : Prop :=
  ∃ (a b : ℕ) (X Y Z U V W : Fin n → Fin n → K), a ≤ R+1 ∧ b ≤ R+1 ∧
    ReverseRows a Y ∧ ReverseRows b Z ∧ Splits (coeffImage R X Y Z) (coeffImage l U V W)

theorem two_reverse_iff (K : Type*) [Field K] (hr : 0 < R) (hR : R ≤ l) (hl : l < n) :
    TwoReverseSplit K n R l ↔ 4*n ≤ 2*R+3*l+2 := by
  constructor
  · rintro ⟨a,b,X,Y,Z,U,V,W,ha,hb,hy,hz,h⟩
    exact reverse_budget h hR hl ha hb hy hz
  intro hs
  let a := n-R-1+2*(n-l)
  let b := R+1-(n-l)
  have h₁ : a ≤ R := by unfold a; omega
  have h₂ : b ≤ R := by unfold b; omega
  have h₃ : a+2*b = n+R+1 := by unfold a b; omega
  have h₄ : a-(n-l)+2*b = l+R+1 := by unfold a b; omega
  have h₅ : n+(n-l) ≤ a+b := by unfold a b; omega
  have h₆ : n+(n-l) ≤ b+b := by unfold b; omega
  have hRn : R < n := by omega
  let f := revIndex hRn a h₁
  let f' := revIndex hRn (a-(n-l)) (by omega)
  let g := revIndex hRn b h₂
  let u := transIndex hl a (a-(n-l))
  let v := transIndex hl b b
  refine ⟨b,b,deltaRow K f - deltaRow K f',shortRow K R g,shortRow K R g,
    deltaRow K u,deltaRow K v,deltaRow K v,by omega,by omega,
    short_reverse hRn b h₂,short_reverse hRn b h₂,?_⟩
  rw [short_coeff]
  intro i j k
  suffices h : topEntry K R (f i) (g j) (g k) - topEntry K R (f' i) (g j) (g k) +
      topEntry K l (u i) (v j) (v k) = topEntry K n i j k by
    change (∑ x, ∑ y, ∑ z, (deltaRow K f i x - deltaRow K f' i x) *
      deltaRow K g j y * deltaRow K g k z * topEntry K R x y z) +
      (∑ x, ∑ y, ∑ z, deltaRow K u i x * deltaRow K v j y * deltaRow K v k z *
      topEntry K l x y z) = topEntry K n i j k
    simpa [deltaRow,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_ite] using h
  unfold f f' g u v
  rw [rev_entry hRn a b n h₁ h₂ h₃,
    rev_entry hRn (a-(n-l)) b l (by omega) h₂ h₄,
    trans_entry hl a b (by omega) (by omega) h₅ h₆]
  unfold topEntry
  split_ifs <;> first | omega | ring

theorem two_reverse_iff_level (K : Type*) [Field K] (hr : 0 < R) (hR : R ≤ l) (hl : l < n) :
    TwoReverseSplit K n R l ↔ splitLevel n R ≤ l := by
  rw [two_reverse_iff K hr hR hl]
  unfold splitLevel
  omega

theorem high_residues (K : Type*) [Field K] (hn : 2 ≤ n) :
    TwoReverseSplit K n (4*n/5) (4*n/5) ↔ n%5 ≠ 1 ∧ n%5 ≠ 2 := by
  rw [two_reverse_iff_level K (by omega) le_rfl (by omega),residue_split hn]
  split_ifs <;> omega

end TongWorld.ArithmeticCuts.TriCut
