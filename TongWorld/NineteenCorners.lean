import TongWorld.NineteenTail
import TongWorld.NineteenWeights

/-! # The exceptional triples for the two rank budgets at order nineteen -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen

variable {K : Type*} [Field K] {A B : Table 19 K}

def cube (xs : List ℕ) : List Label :=
  xs.flatMap (fun x => xs.flatMap (fun y => xs.map (fun z => (x,y,z))))

private theorem corner_of_cube {a : ℕ} {xs : List ℕ}
    (he : ∀ {T : Table 19 K} {u : ℕ}, u ∈ xs → Contains (orders T) u → 18-a ≤ tailDim T a)
    {m : Label} (hm : m ∈ cube xs)
    (hu : Uses m (orders A) (orders (turn A)) (orders (turn (turn A)))) :
    Corner a A := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hm
  obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact ⟨he hx hu.1,he hy hu.2.1,he hz hu.2.2⟩

namespace Q415

def ends : List ℕ := [229376, 360448, 425984, 458752]

def exceptional : List Label :=
  [(394496,394496,328960),(394496,394496,394496)] ++ cube ends

private theorem positions : ∀ u ∈ ends, ∃ i j k : Fin 19,
    15 ≤ i.val ∧ i < j ∧ j < k ∧
      u.testBit i.val = true ∧ u.testBit j.val = true ∧ u.testBit k.val = true := by
  intro u hu
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact ⟨15,16,17,by decide⟩
  · exact ⟨15,16,18,by decide⟩
  · exact ⟨15,17,18,by decide⟩
  · exact ⟨16,17,18,by decide⟩

private theorem end_dim {u : ℕ} (h : u ∈ ends) (hp : Contains (orders A) u) :
    18-15 ≤ tailDim A 15 := by
  obtain ⟨i,j,k,hi,hij,hjk,pi,pj,pk⟩ := positions u h
  have di := tailDim_pivot (hp i pi) hi (Fin.lt_def.mp hij)
  have dj := tailDim_pivot (hp j pj) le_rfl (Fin.lt_def.mp hjk)
  have dk := tailDim_pivot (hp k pk) le_rfl k.isLt
  omega

theorem handle_four (K : Type*) [Field K] {m : Label} (hm : m ∈ exceptional) :
    Handles 15 14 K m := by
  intro A B h hu
  rcases List.mem_append.mp hm with hm|hm
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact .inl (.inl (Case1.weighted_1 h hu))
    exact .inl (.inl (Case2.weighted_2 h hu))
  exact .inr (corner_of_cube (fun hx hp => end_dim hx hp) hm hu)

end Q415

namespace Q516

def ends : List ℕ := [245760, 376832, 442368, 475136, 491520]

def exceptional : List Label :=
  cube ends

private theorem positions : ∀ u ∈ ends, ∃ i j k l : Fin 19,
    14 ≤ i.val ∧ i < j ∧ j < k ∧ k < l ∧
      u.testBit i.val = true ∧ u.testBit j.val = true ∧ u.testBit k.val = true ∧ u.testBit l.val = true := by
  intro u hu
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact ⟨14,15,16,17,by decide⟩
  · exact ⟨14,15,16,18,by decide⟩
  · exact ⟨14,15,17,18,by decide⟩
  · exact ⟨14,16,17,18,by decide⟩
  · exact ⟨15,16,17,18,by decide⟩

private theorem end_dim {u : ℕ} (h : u ∈ ends) (hp : Contains (orders A) u) :
    18-14 ≤ tailDim A 14 := by
  obtain ⟨i,j,k,l,hi,hij,hjk,hkl,pi,pj,pk,pl⟩ := positions u h
  have di := tailDim_pivot (hp i pi) hi (Fin.lt_def.mp hij)
  have dj := tailDim_pivot (hp j pj) le_rfl (Fin.lt_def.mp hjk)
  have dk := tailDim_pivot (hp k pk) le_rfl (Fin.lt_def.mp hkl)
  have dl := tailDim_pivot (hp l pl) le_rfl l.isLt
  omega

theorem handle_five (K : Type*) [Field K] {m : Label} (hm : m ∈ exceptional) :
    Handles 14 15 K m := by
  intro A B h hu
  exact .inr (corner_of_cube (fun hx hp => end_dim hx hp) hm hu)

end Q516

end TongWorld.ArithmeticCuts.TriCut.Nineteen
