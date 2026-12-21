import CapColumns

namespace Edge38
open Route7 Route38 Seven Finset Reflection019

theorem fill3 {A : Finset ℤ} (n : A.card=7) {u v w : ℤ}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (uv : u≠v) (uw : u≠w) (vw : v≠w) :
    ∃ r x y z : ℤ, r≠u ∧ r≠v ∧ r≠w ∧ r∈A ∧ A=insert r {u,v,w,x,y,z} := by
  let S := ({u,v,w} : Finset ℤ)
  have le : S ⊆ A := insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have count : S.card=3 := by simp [S,card_insert_of_notMem,uv,uw,vw]
  have size : (A \ S).card=4 := by rw [card_sdiff_of_subset le,n,count]
  obtain ⟨r,hr⟩ := card_pos.mp (show 0<(A \ S).card by omega)
  have hs := (mem_sdiff.mp hr).2
  simp only [S,mem_insert,mem_singleton,not_or] at hs
  have rest : ((A \ S).erase r).card=3 := by rw [card_erase_of_mem hr,size]
  obtain ⟨x,y,z,_,_,_,eq⟩ := card_eq_three.mp rest
  have tot := insert_erase hr
  rw [eq] at tot
  have cover := sdiff_union_of_subset le
  rw [← tot] at cover
  refine ⟨r,x,y,z,hs.1,hs.2.1,hs.2.2,(mem_sdiff.mp hr).1,?_⟩
  rw [← cover]
  ext a
  simp only [S,mem_insert,mem_union,mem_singleton]
  tauto

theorem fill4 {A : Finset ℤ} (n : A.card=7) {u v w q : ℤ}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hq : q ∈ A)
    (uv : u≠v) (uw : u≠w) (uq : u≠q) (vw : v≠w) (vq : v≠q) (wq : w≠q) :
    ∃ r x y : ℤ, r≠u ∧ r≠v ∧ r≠w ∧ r≠q ∧ r∈A ∧ A=insert r {u,v,w,q,x,y} := by
  let S := ({u,v,w,q} : Finset ℤ)
  have le : S ⊆ A := insert_subset hu
    (insert_subset hv (insert_subset hw (singleton_subset_iff.mpr hq)))
  have count : S.card=4 := by simp [S,card_insert_of_notMem,uv,uw,uq,vw,vq,wq]
  have size : (A \ S).card=3 := by rw [card_sdiff_of_subset le,n,count]
  obtain ⟨r,hr⟩ := card_pos.mp (show 0<(A \ S).card by omega)
  have hs := (mem_sdiff.mp hr).2
  simp only [S,mem_insert,mem_singleton,not_or] at hs
  have rest : ((A \ S).erase r).card=2 := by rw [card_erase_of_mem hr,size]
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp rest
  have tot := insert_erase hr
  rw [eq] at tot
  have cover := sdiff_union_of_subset le
  rw [← tot] at cover
  refine ⟨r,x,y,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,(mem_sdiff.mp hr).1,?_⟩
  rw [← cover]
  ext a
  simp only [S,mem_insert,mem_union,mem_singleton]
  tauto

theorem guard_one {A : Finset ℤ} {u : ℤ} (h : Full A u u) : Guard A 2 [u] := by
  simp [Guard,h]

theorem guard_two {A : Finset ℤ} {u v : ℤ} (h1 : Full A u v) (h2 : Full A v u) :
    Guard A 3 [u,v] := by
  intro x hx y hy ne
  have xy : x≠y := ne.resolve_left (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · contradiction
  · exact h1
  · exact h2
  · contradiction

theorem guard_almost {A : Finset ℤ} {u v : ℤ} (h1 : Almost A u v) (h2 : Almost A v u) :
    Guard A 4 [u,v] := by
  intro x hx y hy ne
  have xy : x≠y := ne.resolve_left (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · contradiction
  · exact h1
  · exact h2
  · contradiction

theorem halves {X Y : List Region} (h : proven (X++Y)) : proven X ∧ proven Y :=
  ⟨fun _ hx => h _ (List.mem_append_left _ hx),fun _ hy => h _ (List.mem_append_right _ hy)⟩
end Edge38
