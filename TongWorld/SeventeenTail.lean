import TongWorld.SeventeenOrders
import TongWorld.SeventeenWeights
import TongWorld.MixedLower

/-! # The nineteen exceptional labels in the fourteen-level test -/

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen
variable {K : Type*} [Field K] {A B : Table 17 K}

abbrev Label := ℕ × ℕ × ℕ

/-- In all three modes the last four coordinates support three
independent vectors. In the third mode even the last three suffice. -/
def Corner (A : Table 17 K) : Prop :=
  3 ≤ tailDim A 13 ∧ 3 ≤ tailDim (turn A) 13 ∧ 3 ≤ tailDim (turn (turn A)) 13 ∧
    3 ≤ tailDim (turn (turn A)) 14

def Handles (K : Type*) [Field K] (m : Label) : Prop :=
  ∀ {A B : Table 17 K}, Splits A B →
    Uses m (orders A) (orders (turn A)) (orders (turn (turn A))) →
    EitherDetected 14 B ∨ Corner A

def endMasks : List ℕ := [57344,90112,106496,114688]

def exceptional : List Label :=
  [(57600,57600,57600),(82560,98944,98944),(98944,98944,98944)] ++
  endMasks.flatMap (fun x => endMasks.map (fun y => (x,y,114688)))

private theorem end_positions : ∀ x ∈ endMasks, ∃ i j k : Fin 17,
    13 ≤ i.val ∧ (x=114688 → 14 ≤ i.val) ∧ i < j ∧ j < k ∧
      x.testBit i.val = true ∧ x.testBit j.val = true ∧ x.testBit k.val = true := by
  decide +kernel

private theorem end_dim {x : ℕ} (hx : x ∈ endMasks) (hp : Contains (orders A) x) :
    3 ≤ tailDim A 13 ∧ (x=114688 → 3 ≤ tailDim A 14) := by
  obtain ⟨i,j,k,hi,hi',hij,hjk,pi,pj,pk⟩ := end_positions x hx
  have h₁ := tailDim_pivot (hp k pk) le_rfl k.isLt
  have h₂ := tailDim_pivot (hp j pj) le_rfl (Fin.lt_def.mp hjk)
  have h₃ := tailDim_pivot (hp i pi) hi (Fin.lt_def.mp hij)
  refine ⟨by omega,fun he => ?_⟩
  have h₄ := tailDim_pivot (hp i pi) (hi' he) (Fin.lt_def.mp hij)
  omega

theorem handle_exceptional (K : Type*) [Field K] {m : Label} (hm : m ∈ exceptional) :
    Handles K m := by
  intro A B h hu
  rcases List.mem_append.mp hm with hm|hm
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact .inl (.inl (Case1.weighted_1 h hu))
    · exact .inl (.inl (Case2.weighted_2 h hu))
    · exact .inl (.inl (Case3.weighted_3 h hu))
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
  have hz := end_dim (by decide : 114688 ∈ endMasks) (A:=turn (turn A)) hu.2.2
  exact .inr ⟨(end_dim hx (A:=A) hu.1).1,(end_dim hy (A:=turn A) hu.2.1).1,hz.1,hz.2 rfl⟩

end TongWorld.ArithmeticCuts.TriCut.Seventeen
