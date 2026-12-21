import CapSelection
import CapSeed

namespace Route38
open Route7 Seven Finset Edge38 Reflection019

theorem clear {T : Chart} {t : ℤ} {p : V}
    (len : T.length=7) (h : Threat (labels T t p)) : clean T = true := by
  have inj := injective len h
  have card : T.toFinset.card=T.length := by
    have n := h.n
    rw [labels_eq,card_image_of_injOn inj] at n
    exact n.trans len.symm
  have nd : T.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup
    (m:=(T:Multiset V))).mp card
  have nothit {x y : V} (hx : x ∈ T) (hy : y ∈ T) (ne : x≠y) : Route7.refl x y ∉ T := by
    intro hr
    have mem (i : V) (hi : i ∈ T) : ev t p i ∈ labels T t p :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hi)
    have eq := h.ap _ (mem y hy) _ (mem x hx) _ (mem _ hr) (by
      simp only [ev,Route7.refl,dot_minus,dot_times]; omega)
    exact ne (inj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) eq.symm)
  unfold clean
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true nd,?_⟩
  by_contra fail
  have test : (T.any fun x => T.any fun y => x != y && T.contains (Route7.refl x y)) = true :=
    by simpa using fail
  simp only [List.any_eq_true,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at test
  obtain ⟨x,hx,y,hy,n,hr⟩ := test
  exact nothit hx hy n hr

private theorem pushLast (X : Chart) (q : V) (t : ℤ) (p : V) :
    labels (X++[q]) t p = insert (ev t p q) (labels X t p) := by
  ext x
  simp [labels]

theorem extension {T : Chart} {u v : V} {m : ℕ}
    (all : proven (extend T u v m)) (len : T.length=6) (t : ℤ) (p : V)
    {A : Finset ℤ} {x : ℤ} (h : Threat A) (he : A = insert x (labels T t p))
    (guard : Guard A m ((T.map (ev t p)).take (front m)))
    (hit : Hit A (ev t p u) (ev t p v) x) : False := by
  obtain ⟨i,hi,iu,j,hj,ju,jv,eq⟩ := hit
  have jj : j≠x := by intro hjx; omega
  rw [he,mem_insert] at hj hi
  obtain ⟨y,hy,rfl⟩ := recover (hj.resolve_left jj)
  let B := T.filter fun y => y != u && y != v
  have ym : y ∈ B := List.mem_filter.mpr ⟨hy,Bool.and_eq_true_iff.mpr
    ⟨bne_iff_ne.mpr (ne_of_apply_ne _ ju),bne_iff_ne.mpr (ne_of_apply_ne _ jv)⟩⟩
  have short : front m ≤ (T.map (ev t p)).length := by
    rw [List.length_map,len]
    unfold front
    split_ifs <;> decide
  rcases hi with ii|hi
  · let q := plus (times 2 u) y
    let R := T.map (times 3) ++ [q]
    have maps : (T.map (times 3)).map (ev (3*t) p) = (T.map (ev t p)).map (affine 0 3) := by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply,ev,dot_times,affine]
      ring
    have e : ev (3*t) p q = affine 0 3 x := by
      unfold ev at eq
      simp only [q,ev,dot_plus,dot_times,affine]
      omega
    have recov : labels R (3*t) p = A.image (affine 0 3) := by
      rw [he,image_insert,pushLast,e]
      simp only [labels,maps]
      congr 1
      ext z
      simp only [List.mem_toFinset,List.mem_map,mem_image]
    have h' := h.scale 0 (by decide : (3:ℤ)≠0)
    rw [← recov] at h'
    have mem : (R,m) ∈ extend T u v m := by
      refine List.mem_map.mpr ⟨R,List.mem_filter.mpr ⟨List.mem_append_right _ ?_,
        clear (by simp [R,len]) h'⟩,rfl⟩
      exact List.mem_map.mpr ⟨_,ym,rfl⟩
    apply all _ mem (3*t) p h'
    change Guard (labels R (3*t) p) m ((R.map (ev (3*t) p)).take (front m))
    have g := guard.scale (by decide : (3:ℤ)≠0)
    rw [recov,show R=T.map (times 3)++[q] from rfl,List.map_append,maps,
      List.take_append_of_le_length (by simpa only [List.length_map] using short),
      ← List.map_take]
    exact g
  · obtain ⟨k,hk,rfl⟩ := recover hi
    let q := plus (times 2 (minus u k)) y
    let R := T++[q]
    have recov : labels R t p=A := by
      have eq' : ev t p q = x := by
        unfold ev at eq
        simp only [q,ev,dot_plus,dot_minus,dot_times]
        omega
      rw [pushLast,eq',← he]
    rw [← recov] at h
    have mem : (R,m) ∈ extend T u v m := by
      refine List.mem_map.mpr ⟨R,List.mem_filter.mpr ⟨List.mem_append_left _ ?_,
        clear (by simp [R,len]) h⟩,rfl⟩
      exact List.mem_flatMap.mpr ⟨k,List.mem_filter.mpr
        ⟨hk,bne_iff_ne.mpr (ne_of_apply_ne _ iu)⟩, List.mem_map.mpr ⟨_,ym,rfl⟩⟩
    apply all _ mem t p h
    change Guard (labels R t p) m ((R.map (ev t p)).take (front m))
    rw [recov,show R=T++[q] from rfl,List.map_append,List.take_append_of_le_length short]
    exact guard

end Route38
