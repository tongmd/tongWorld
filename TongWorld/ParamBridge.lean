import TongWorld.ParamCriterion
import TongWorld.ParamSample

/-! # Lifting a one-parameter minor to the integers -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut

variable {n L p : ℕ}

def paramId (n : ℕ) (i : Fin n) : V n ℤ := Pi.single i 1

def paramChange (F : Table n ℤ) (U : Fin n → V n ℤ) : Table n ℤ :=
  modeChange F U (paramId n) (paramId n)

private theorem paramChange_apply (F : Table n ℤ) (U : Fin n → V n ℤ) (i j k : Fin n) :
    paramChange F U i j k = ∑ a, U i a * F a j k := by
  simp [paramChange,modeChange,paramId,Pi.single_apply,mul_ite,ite_mul]

/-- Specialize only the first change of coordinates. -/
def paramRows (X Y : Fin n → V n (ZMod p)) (t : ℤ) : Fin n → V n ℤ :=
  fun i j => (1-t) * liftRows X i j + t * liftRows Y i j

private theorem param_affine (F : Table n ℤ) (X Y : Fin n → V n (ZMod p)) (t : ℤ)
    (s : Fin 3 → Fin n) (u v : Arm n L) :
    paramMatrix (test s (paramChange F (liftRows X)) u v)
      (test s (paramChange F (liftRows Y)) u v) t =
      test s (paramChange F (paramRows X Y t)) u v := by
  have h (i j k : Fin n) :
      paramChange F (paramRows X Y t) i j k =
        (1-t)*paramChange F (liftRows X) i j k + t*paramChange F (liftRows Y) i j k := by
    simp only [paramChange_apply,paramRows,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ext i j
  simp only [paramMatrix,of_apply,test,cut,Int.cast_id,h]
  split_ifs <;> ring

variable [NeZero n]

theorem block_affine {K : Type*} [Field K] (B : Table n K) (f g h : V n K) (x : K)
    (i j : Slot n) :
    block (slice B f) (slice B (fun a => (1-x)*g a+x*h a)) (slice B (Pi.single 0 1)) i j =
      (1-x)*block (slice B f) (slice B g) (slice B (Pi.single 0 1)) i j +
      x*block (slice B f) (slice B h) (slice B (Pi.single 0 1)) i j := by
  have he (a b : Fin n) : slice B (fun r => (1-x)*g r+x*h r) a b =
      (1-x)*slice B g a b + x*slice B h a b := by
    simp only [slice,of_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hu : i.1+j.1=0 ∨ i.1+j.1=1 ∨ i.1+j.1=2 := by omega
  rcases hu with hu|hu|hu <;>
    simp [block,hu,he] <;> split_ifs <;> ring

variable [Fact p.Prime]

private noncomputable def ends (hn : 3 ≤ n) (z : ZMod p) (f g : V n (ZMod p)) : Fin n → V n (ZMod p) :=
  Function.extend (Fin.castLE hn) (fun a i => z * ![Pi.single 0 1,f,g] a i) 0

private theorem endpoint (hn : 3 ≤ n) (F : Table n ℤ) (z : ZMod p) (f g : V n (ZMod p))
    (i j : Slot n) :
    (cut (K:=ℤ) (Fin.castLE hn) (paramChange F (liftRows (ends hn z f g))) i j : RatFunc (ZMod p)) =
      block (slice (paramTable (z • reduce p F)) (paramVec f))
        (slice (paramTable (z • reduce p F)) (paramVec g))
        (slice (paramTable (z • reduce p F)) (Pi.single 0 1)) i j := by
  let B := paramTable (z • reduce p F)
  have h (a : Fin 3) (j k : Fin n) :
      (paramChange F (liftRows (ends hn z f g)) (Fin.castLE hn a) j k : RatFunc (ZMod p)) =
      ![slice B (Pi.single 0 1),slice B (paramVec f),slice B (paramVec g)] a j k := by
    have h₀ : paramVec (K:=ZMod p) (n:=n) (Pi.single 0 1) = Pi.single 0 1 := by
      funext l
      simp [paramVec,Pi.single_apply,apply_ite RatFunc.C]
    have he : ![slice B (Pi.single 0 1),slice B (paramVec f),slice B (paramVec g)] a =
        slice B (paramVec (![Pi.single 0 1,f,g] a)) := by
      fin_cases a
      · exact congrArg (slice B) h₀.symm
      · rfl
      · rfl
    rw [he,paramChange_apply,← map_intCast (RatFunc.C : ZMod p →+* RatFunc (ZMod p))]
    simp only [slice,of_apply,Int.cast_sum,Int.cast_mul,liftRows,ends,
      (Fin.castLE_injective hn).extend_apply,Int.cast_natCast,ZMod.natCast_zmod_val,
      map_sum,map_mul,paramVec,B,paramTable,Pi.smul_apply,smul_eq_mul,reduce]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [cut,pick,apply_ite Int.cast,Int.cast_zero,Int.cast_neg,h,block,of_apply,B]

/-- A rational-function minor on the scaled residue produces a nonzero
integer minor. The interpolation index has only 2L+1 possible values. -/
theorem param_bridge (hn : 3 ≤ n) (F : Table n ℤ) (z : ZMod p)
    (h : Param L (z • reduce p F)) :
    ∃ (X Y : Fin n → V n (ZMod p)) (t : Fin (Fintype.card (Fin L ⊕ Fin L)+1))
      (s : Fin 3 → Fin n) (u v : Arm n L),
      (test s (paramChange F (paramRows X Y (t.val:ℤ))) u v).det ≠ 0 := by
  obtain ⟨f,g,k,hM⟩ := h
  let B := paramTable (z • reduce p F)
  let x : RatFunc (ZMod p) := RatFunc.X
  let M := block (slice B (paramVec f))
    (slice B (fun i => (1-x)*paramVec g i+x*paramVec k i))
    (slice B (Pi.single 0 1))
  let X := ends hn z f g
  let Y := ends hn z f k
  let s := Fin.castLE hn
  let T := paramChange F (liftRows X)
  let U := paramChange F (liftRows Y)
  have hcut (i j : Slot n) :
      (1-x)*(cut (K:=ℤ) s T i j : RatFunc (ZMod p)) +
        x*(cut (K:=ℤ) s U i j : RatFunc (ZMod p)) = M i j := by
    unfold s T U X Y M B
    rw [endpoint,endpoint,block_affine]
  rw [two_mul] at hM
  obtain ⟨r,c,hdet⟩ := flat_minor_of_le M hM
  let e : Fin L ⊕ Fin L ≃ Fin (L+L) := finSumFinEquiv
  let u : Arm n L := fun a => (r (e (.inl a)),c (e (.inl a)))
  let v : Arm n L := fun a => (c (e (.inr a)),r (e (.inr a)))
  have he : paramMatrix (test s T u v) (test s U u v) x =
      (M.submatrix r c).submatrix e e := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> exact hcut _ _
  obtain ⟨t,ht⟩ := param_sample (test s T u v) (test s U u v) x
    (by rw [he,det_submatrix_equiv_self]; exact hdet)
  exact ⟨X,Y,t,s,u,v,by rwa [← param_affine]⟩

end TongWorld.ArithmeticCuts.Pencil
