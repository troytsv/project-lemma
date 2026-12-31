import TraceSufficient

/- The ternary example at length four. Enumerate possible choices of the
   four supplied letters, with coincident parents for coalitions of size one. -/
namespace ShortTrace.Ternary
set_option autoImplicit false

private def row (a b c d : Fin 3) : Word 4 3 :=
  fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def line (a b : Fin 3) := row a b (a + b) (a + 2 * b)

def plane : Code 4 3 := (List.finRange 3).flatMap fun a =>
  (List.finRange 3).map fun b => line a b

local instance : DecidableEq (Word 4 3) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨fun h => funext h, fun h i => congrFun h i⟩

private def choices (u v : Word 4 3) : Code 4 3 :=
  [u 0, v 0].flatMap fun a => [u 1, v 1].flatMap fun b =>
  [u 2, v 2].flatMap fun c => [u 3, v 3].map fun d => row a b c d

theorem agreement : ∀ u ∈ plane, ∀ v ∈ plane, u ≠ v → agree u v = 1 := by
  decide +kernel

private theorem parent : ∀ u ∈ plane, ∀ v ∈ plane, ∀ z ∈ choices u v,
    3 ≤ agree u z ∨ 3 ≤ agree v z := by
  intro u hu v hv z hz
  have supply (i : Fin 4) : u i = z i ∨ v i = z i := by
    have pick {a b c : Fin 3} (h : c ∈ [a,b]) : a = c ∨ b = c := by
      rcases List.mem_cons.mp h with e | e
      · exact .inl e.symm
      · exact .inr (List.mem_singleton.mp e).symm
    unfold choices at hz
    obtain ⟨a,ha,hbcd⟩ := List.mem_flatMap.mp hz
    obtain ⟨b,hb,hcd⟩ := List.mem_flatMap.mp hbcd
    obtain ⟨c,hc,hds⟩ := List.mem_flatMap.mp hcd
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp hds
    rw [← eq]
    have split : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases split i with e | e | e | e <;> subst i
    · exact pick ha
    · exact pick hb
    · exact pick hc
    · exact pick hd
  obtain ⟨i,common⟩ : ∃ i, u i = v i := by
    by_cases e : u = v
    · exact ⟨0,congrFun e 0⟩
    have one : (hits u v).length = 1 := agreement u hu v hv e
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (l := hits u v) (by omega)
    exact ⟨j,scored_iff.mp hj⟩
  -- Both parents hit i. Even after deleting v's copy, the lists cover all four positions.
  have vhit : i ∈ hits v z := by
    apply scored_iff.mpr
    rcases supply i with h | h
    · exact common.symm.trans h
    · exact h
  have nd : (hits v z).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange 4)
  have cover : List.finRange 4 ⊆ hits u z ++ (hits v z).erase i := by
    intro j _
    apply List.mem_append.mpr
    by_cases e : j = i
    · subst j
      exact .inl (scored_iff.mpr (common.trans (scored_iff.mp vhit)))
    rcases supply j with h | h
    · exact .inl (scored_iff.mpr h)
    · exact .inr (nd.mem_erase_iff.mpr ⟨e,scored_iff.mpr h⟩)
  have total := (List.nodup_finRange 4).length_le_of_subset cover
  rw [List.length_finRange,List.length_append,List.length_erase_of_mem vhit] at total
  unfold agree
  omega

private theorem supplied {u v z : Word 4 3} (h : ∀ i, z i ∈ [u i,v i]) :
    z ∈ choices u v := by
  unfold choices
  refine List.mem_flatMap.mpr ⟨z 0,h 0,?_⟩
  refine List.mem_flatMap.mpr ⟨z 1,h 1,?_⟩
  refine List.mem_flatMap.mpr ⟨z 2,h 2,?_⟩
  refine List.mem_map.mpr ⟨z 3,h 3,?_⟩
  funext i
  have split : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases split i with e | e | e | e <;> subst i <;> rfl

private theorem two (Y : Code 4 3) (ne : Y ≠ []) (small : Y.length ≤ 2) :
    ∃ u v, u ∈ Y ∧ v ∈ Y ∧ Y ⊆ [u,v] := by
  cases Y with
  | nil => exact False.elim (ne rfl)
  | cons u rest =>
    cases rest with
    | nil => exact ⟨u,u,by simp,by simp,fun _ h => List.mem_cons.mpr (.inr h)⟩
    | cons v tail =>
      cases tail with
      | nil => exact ⟨u,v,by simp,by simp,fun _ h => h⟩
      | cons w more =>
        simp only [List.length_cons] at small
        omega

theorem traces : Traces plane 2 := by
  intro Y _ ne small sub z desc x hx out
  obtain ⟨u,v,hu,hv,inside⟩ := two Y ne small
  have hz (i : Fin 4) : z i ∈ [u i,v i] := by
    obtain ⟨y,hy,ey⟩ := desc i
    have h := inside hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    rcases h with rfl | rfl
    · exact .inl ey.symm
    · exact .inr ey.symm
  have cover : hits x z ⊆ hits x u ++ hits x v := by
    intro i hi
    have e := scored_iff.mp hi
    have zi := hz i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at zi
    apply List.mem_append.mpr
    rcases zi with a | b
    · exact .inl (scored_iff.mpr (e.trans a))
    · exact .inr (scored_iff.mpr (e.trans b))
  have nd : (hits x z).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange 4)
  have le := nd.length_le_of_subset cover
  rw [List.length_append] at le
  change agree x z ≤ agree x u + agree x v at le
  rw [agreement x hx u (sub hu) (fun e => out (e.symm ▸ hu)),
      agreement x hx v (sub hv) (fun e => out (e.symm ▸ hv))] at le
  rcases parent u (sub hu) v (sub hv) z (supplied hz) with h | h
  · exact ⟨u,hu,by omega⟩
  · exact ⟨v,hv,by omega⟩

theorem example_at_two :
    plane.Nodup ∧ plane.length = 9 ∧ Traces plane 2 ∧ Repeated plane ∧
    NoConstant plane ∧ (∀ y ∈ plane, ∀ i, Mark plane y i) ∧
    ¬ Single plane ∧ bound 2 3 = 3 := by
  refine ⟨by decide +kernel,by decide +kernel,traces,?_,?_,?_,?_,by decide⟩
  · unfold Repeated Mark
    decide +kernel
  · unfold NoConstant ConstantAt
    decide +kernel
  · unfold Mark
    decide +kernel
  · unfold Single Mark
    decide +kernel

private def group : Code 4 3 := [line 0 0,line 0 1,line 0 2]
private def descendant := row 0 0 1 1

theorem fails_three : ¬ Traces plane 3 := by
  intro tr
  have sub : ∀ u ∈ group, u ∈ plane := by decide +kernel
  have d : Desc group descendant := by unfold Desc; decide +kernel
  have bad : ∀ y ∈ group, ¬ agree (line 1 0) descendant < agree y descendant :=
    by decide +kernel
  obtain ⟨y,hy,win⟩ := tr group (by decide +kernel) (by decide +kernel) (by decide)
    (fun _ h => sub _ h) descendant d (line 1 0) (by decide +kernel) (by decide +kernel)
  exact bad y hy win

end ShortTrace.Ternary
