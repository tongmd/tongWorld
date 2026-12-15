import TongWorld.AxisBudget
import TongWorld.SplitLevel

/-! # Sharpness for two reverse axes, with arbitrary linear maps on the remainder -/
namespace TongWorld.ArithmeticCuts.TriCut

open Matrix
variable {n a b R l s : ℕ} {K : Type*} [Field K]

def coeffImage (R : ℕ) (X Y Z : Fin n → Fin n → K) : Table n K :=
 fun i j k => ∑ x, ∑ y, ∑ z, X i x * Y j y * Z k z *
   (if x.val+y.val+z.val+1=R then 1 else 0)

variable {X Y Z U V W : Fin n → Fin n → K}

theorem turn_coeff : turn (coeffImage R X Y Z) = coeffImage R Y Z X := by
  funext i j k
  unfold turn coeffImage
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  rw [show x.val+y.val+z.val = y.val+z.val+x.val from by omega]
  ac_rfl

variable [NeZero n]

theorem start_rank (hs:s≤n) (hx: ∀ x, x.val+s<R → X 0 x=0) :
    (startSlice (coeffImage R X Y Z)).rank ≤ s := by
  let e := Fin.castLEEmb hs
  let D (y : Fin n) (j : Fin n) := ∑ x, ∑ z, X 0 x * Z j.rev z *
    (if x.val+y.val+z.val+1=R then 1 else 0)
  have hz (y : Fin n) (hy:s≤y.val) (j : Fin n) : D y j=0 := by
    unfold D
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z _ => ?_
    split_ifs with h
    · rw [hx x (by omega),zero_mul,zero_mul]
    · rw [mul_zero]
  let U : Matrix (Fin n) (Fin s) K := .of fun i y => Y i (e y)
  let V : Matrix (Fin s) (Fin n) K := .of fun y j => D (e y) j
  have he : startSlice (coeffImage R X Y Z) = U*V := by
    ext i j
    simp only [startSlice,coeffImage,U,V,Matrix.mul_apply,Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (Fintype.sum_of_injective e e.injective
      (fun y => Y i (e y) * D (e y) j) (fun y => Y i y * D y j) ?_ (fun _ => rfl)).symm
    · unfold D
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun z _ => ?_
      ac_rfl
    · intro y hy
      have hsy:s≤y.val:= by
        by_contra! hs'
        exact hy ⟨⟨y.val,hs'⟩,rfl⟩
      simp only [hz y hsy,mul_zero]
  rw [he]
  exact (rank_mul_le_left _ _).trans U.rank_le_width

theorem coeff_starts (hl : l ≤ n) : Starts l (coeffImage l U V W) := by
  unfold Starts
  rw [turn_coeff,turn_coeff]
  exact ⟨start_rank hl (fun _ h => by omega),start_rank hl (fun _ h => by omega),
    start_rank hl (fun _ h => by omega)⟩

def ReverseRows (a : ℕ) (X : Fin n → Fin n → K) : Prop :=
  (∀ i x, a ≤ i.val → X i x = 0) ∧ (∀ x, x.val+1 < a → X 0 x = 0)

theorem coeff_reversed (hR : R < n) (ha : a ≤ R+1) (hx : ReverseRows a X) :
    ReversedAxis R a (coeffImage R X Y Z) := by
  refine ⟨fun i j k h => ?_,?_⟩
  · simp [coeffImage,fun x => hx.1 i x h]
  have he := start_rank (s:=R+1-a) (n:=n) (R:=R) (X:=X) (Y:=Y) (Z:=Z)
    (by omega) (fun x h => hx.2 x (by omega))
  omega

/-- The first map of the shorter coefficient is unrestricted. The second
and third allow arbitrary entries on the active rows, except for the
initial zeros of their zeroth rows. All three longer maps are unrestricted. -/
theorem reverse_budget (h : Splits (coeffImage R X Y Z) (coeffImage l U V W))
    (hR : R ≤ l) (hl : l < n) (ha : a ≤ R+1) (hb : b ≤ R+1)
    (hy : ReverseRows a Y) (hz : ReverseRows b Z) :
    4*n ≤ 2*R+3*l+2 := by
  have ht := h.turn
  rw [turn_coeff,turn_coeff] at ht
  refine axis_budget (b:=b) ht hl (coeff_starts hl.le) (coeff_reversed (by omega) ha hy) ?_
  rw [turn_coeff]
  exact coeff_reversed (by omega) hb hz

omit [NeZero n] in
theorem split_min (hR : R ≤ l) (h : 4*n ≤ 2*R+3*l+2) : splitLevel n R ≤ l := by
  unfold splitLevel
  omega

omit [NeZero n] in
theorem residue_split (hn : 2 ≤ n) : splitLevel n (4*n/5) =
    (4*n/5) + (if n%5=1 ∨ n%5=2 then 1 else 0) := by
  unfold splitLevel
  obtain ⟨q,c,hc,rfl⟩ : ∃ q c : ℕ, c<5 ∧ n=5*q+c := ⟨n/5,n%5,by omega,by omega⟩
  interval_cases c <;> split_ifs <;> omega

end TongWorld.ArithmeticCuts.TriCut
