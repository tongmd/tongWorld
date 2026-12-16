import TongWorld.DuoRule
import TongWorld.DuoSample
import TongWorld.ParamBridge

/-! # Integer minors from a rational function field in two variables -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut

variable {n L p : ℕ}

private def betweenRows (U W : Fin n → V n ℤ) (t : ℤ) : Fin n → V n ℤ :=
  fun i j => (1-t)*U i j + t*W i j

/-- Specialize the two parameters in the first change of coordinates. -/
def duoRows (X Y U W : Fin n → V n (ZMod p)) (x y : ℤ) : Fin n → V n ℤ :=
  betweenRows (paramRows X Y x) (paramRows U W x) y

private theorem between_test (F : Table n ℤ) (U W : Fin n → V n ℤ) (t : ℤ)
    (s : Fin 3 → Fin n) (u v : Arm n L) :
    paramMatrix (test s (paramChange F U) u v) (test s (paramChange F W) u v) t =
      test s (paramChange F (betweenRows U W t)) u v := by
  have he (R : Fin n → V n ℤ) (i j k : Fin n) :
      paramChange F R i j k = ∑ a, R i a * F a j k := by
    simp [paramChange,modeChange,paramId,Pi.single_apply,mul_ite,ite_mul]
  have h (i j k : Fin n) :
      paramChange F (betweenRows U W t) i j k =
        (1-t)*paramChange F U i j k + t*paramChange F W i j k := by
    simp only [he,betweenRows,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ext i j
  simp only [paramMatrix,of_apply,test,cut,Int.cast_id,h]
  split_ifs <;> ring

private theorem duo_affine (F : Table n ℤ) (X Y U W : Fin n → V n (ZMod p)) (x y : ℤ)
    (s : Fin 3 → Fin n) (u v : Arm n L) :
    duoMatrix (test s (paramChange F (liftRows X)) u v)
      (test s (paramChange F (liftRows Y)) u v)
      (test s (paramChange F (liftRows U)) u v)
      (test s (paramChange F (liftRows W)) u v) x y =
      test s (paramChange F (duoRows X Y U W x y)) u v := by
  unfold duoMatrix
  rw [between_test,between_test]
  unfold duoRows
  rw [← between_test F (paramRows X Y x) (paramRows U W x) y]
  ext i j
  simp only [paramMatrix,of_apply,Int.cast_id]
  rfl

variable [NeZero n] [Fact p.Prime]

private noncomputable def corner (hn : 3 ≤ n) (z : ZMod p)
    (f g : V n (ZMod p)) : Fin n → V n (ZMod p) :=
  Function.extend (Fin.castLE hn) (fun a i => z * ![Pi.single 0 1,f,g] a i) 0

private theorem corner_cut (hn : 3 ≤ n) (F : Table n ℤ) (z : ZMod p)
    (f g : V n (ZMod p)) (i j : Slot n) :
    (cut (K:=ℤ) (Fin.castLE hn) (paramChange F (liftRows (corner hn z f g))) i j :
      RatFunc (RatFunc (ZMod p))) =
      block (slice (paramTable (paramTable (z • reduce p F))) (paramVec (paramVec f)))
        (slice (paramTable (paramTable (z • reduce p F))) (paramVec (paramVec g)))
        (slice (paramTable (paramTable (z • reduce p F))) (Pi.single 0 1)) i j := by
  let B := paramTable (paramTable (z • reduce p F))
  have he (R : Fin n → V n ℤ) (i j k : Fin n) :
      paramChange F R i j k = ∑ a, R i a * F a j k := by
    simp [paramChange,modeChange,paramId,Pi.single_apply,mul_ite,ite_mul]
  have h (a : Fin 3) (j k : Fin n) :
      (paramChange F (liftRows (corner hn z f g)) (Fin.castLE hn a) j k :
        RatFunc (RatFunc (ZMod p))) =
      ![slice B (Pi.single 0 1),slice B (paramVec (paramVec f)),
        slice B (paramVec (paramVec g))] a j k := by
    have h₀ : paramVec (paramVec (K:=ZMod p) (n:=n) (Pi.single 0 1)) = Pi.single 0 1 := by
      funext l
      simp [paramVec,Pi.single_apply,apply_ite RatFunc.C]
    have ht : ![slice B (Pi.single 0 1),slice B (paramVec (paramVec f)),
        slice B (paramVec (paramVec g))] a =
        slice B (paramVec (paramVec (![Pi.single 0 1,f,g] a))) := by
      fin_cases a
      · exact congrArg (slice B) h₀.symm
      · rfl
      · rfl
    rw [ht,he,← map_intCast (RatFunc.C : RatFunc (ZMod p) →+* RatFunc (RatFunc (ZMod p))),
      ← map_intCast (RatFunc.C : ZMod p →+* RatFunc (ZMod p))]
    simp only [slice,of_apply,Int.cast_sum,Int.cast_mul,liftRows,corner,
      (Fin.castLE_injective hn).extend_apply,Int.cast_natCast,ZMod.natCast_zmod_val,
      map_sum,map_mul,paramVec,B,paramTable,Pi.smul_apply,smul_eq_mul,reduce]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [cut,pick,apply_ite Int.cast,Int.cast_zero,Int.cast_neg,h,block,of_apply,B]

private theorem line_cut (hn : 3 ≤ n) (F : Table n ℤ) (z : ZMod p)
    (f g g' : V n (ZMod p)) (i j : Slot n) :
    let x : RatFunc (RatFunc (ZMod p)) := RatFunc.C (RatFunc.X : RatFunc (ZMod p))
    (1-x)*(cut (K:=ℤ) (Fin.castLE hn) (paramChange F (liftRows (corner hn z f g))) i j :
      RatFunc (RatFunc (ZMod p))) +
    x*(cut (K:=ℤ) (Fin.castLE hn) (paramChange F (liftRows (corner hn z f (g+g')))) i j :
      RatFunc (RatFunc (ZMod p))) =
      block (slice (paramTable (paramTable (z • reduce p F))) (paramVec (paramVec f)))
        (slice (paramTable (paramTable (z • reduce p F))) (paramVec (lineVec g g')))
        (slice (paramTable (paramTable (z • reduce p F))) (Pi.single 0 1)) i j := by
  dsimp only
  rw [corner_cut,corner_cut,← block_affine]
  have he : paramVec (lineVec g g') = fun a =>
      (1-RatFunc.C (RatFunc.X : RatFunc (ZMod p)))*paramVec (paramVec g) a +
        RatFunc.C (RatFunc.X : RatFunc (ZMod p))*paramVec (paramVec (g+g')) a := by
    funext a
    simp only [paramVec,lineVec,Pi.add_apply,map_add,map_mul]
    ring
  rw [he]

/-- The four corner changes have coefficients lifted from the finite field.
Each interpolation index belongs to the interval from zero to twice L. -/
theorem duo_bridge (hn : 3 ≤ n) (F : Table n ℤ) (z : ZMod p)
    (h : DuoParam L (z • reduce p F)) :
    ∃ (X Y U W : Fin n → V n (ZMod p)) (i j : Fin (Fintype.card (Fin L ⊕ Fin L)+1))
      (s : Fin 3 → Fin n) (u v : Arm n L),
      (test s (paramChange F (duoRows X Y U W (i.val:ℤ) (j.val:ℤ))) u v).det ≠ 0 := by
  obtain ⟨f,g,g',k,k',hM⟩ := h
  let B := paramTable (paramTable (z • reduce p F))
  let x : RatFunc (RatFunc (ZMod p)) := RatFunc.C (RatFunc.X : RatFunc (ZMod p))
  let y : RatFunc (RatFunc (ZMod p)) := RatFunc.X
  let M := block (slice B (paramVec (paramVec f)))
    (slice B (fun i => (1-y)*paramVec (lineVec g g') i + y*paramVec (lineVec k k') i))
    (slice B (Pi.single 0 1))
  let X := corner hn z f g
  let Y := corner hn z f (g+g')
  let U := corner hn z f k
  let W := corner hn z f (k+k')
  let s := Fin.castLE hn
  let T := fun R : Fin n → V n (ZMod p) => paramChange F (liftRows R)
  have hcut (i j : Slot n) :
      (1-y)*((1-x)*(cut (K:=ℤ) s (T X) i j : RatFunc (RatFunc (ZMod p))) +
        x*(cut (K:=ℤ) s (T Y) i j : RatFunc (RatFunc (ZMod p)))) +
      y*((1-x)*(cut (K:=ℤ) s (T U) i j : RatFunc (RatFunc (ZMod p))) +
        x*(cut (K:=ℤ) s (T W) i j : RatFunc (RatFunc (ZMod p)))) = M i j := by
    unfold s T X Y U W M B x
    rw [block_affine, line_cut, line_cut]
  rw [two_mul] at hM
  obtain ⟨r,c,hdet⟩ := flat_minor_of_le M hM
  let e : Fin L ⊕ Fin L ≃ Fin (L+L) := finSumFinEquiv
  let u : Arm n L := fun a => (r (e (.inl a)),c (e (.inl a)))
  let v : Arm n L := fun a => (c (e (.inr a)),r (e (.inr a)))
  let A := fun R : Fin n → V n (ZMod p) => test s (T R) u v
  have he : duoMatrix (A X) (A Y) (A U) (A W) x y =
      (M.submatrix r c).submatrix e e := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> exact hcut _ _
  obtain ⟨i,j,hij⟩ := duo_sample (A X) (A Y) (A U) (A W) x y
    (by rw [he,det_submatrix_equiv_self]; exact hdet)
  exact ⟨X,Y,U,W,i,j,s,u,v,by rw [← duo_affine]; exact hij⟩

end TongWorld.ArithmeticCuts.Pencil
