import CapForce

namespace Route38
open Seven Finset Reflection019 Route7 Edge38

private theorem move {S D : Region} {m : Link} {t : ℤ} {p : V}
    (ok : fits S D m = true) (child : Protected D) (bad : Threat (labels S.1 t p))
    (req : Guard (labels S.1 t p) S.2 ((S.1.map (ev t p)).take (front S.2))) (h : dot p m.axis=0) : False := by
  let k := m.den * pick m.axis m.axis
  let v : V := (dot p m.a,dot p m.b,dot p m.c,0)
  let w := k*t + dot p m.origin
  simp only [fits,covers,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true,
    List.contains_iff_mem,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨nd,np⟩,len⟩,maps⟩,_⟩,md⟩ := ok
  have hk : k ≠ 0 := mul_ne_zero nd np
  have left : (S.1.map (ev t p)).map (affine 0 k) =
      (S.1.map (src m)).map (ev (k*t) p) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,ev,src,affine,dot_times,projected h,k]
    ring
  have right : (D.1.map (dst m)).map (ev (k*t) p) = D.1.map (ev w v) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,ev,dst,dot_plus,dot_times,w,v]
    unfold dot
    ring
  have sub : (labels S.1 t p).image (affine 0 k) ⊆ labels D.1 w v := by
    intro x hx
    have hx' : x ∈ (S.1.map (ev t p)).map (affine 0 k) := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact List.mem_map_of_mem (List.mem_toFinset.mp hy)
    rw [left] at hx'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx'
    apply List.mem_toFinset.mpr
    rw [← right]
    exact List.mem_map_of_mem (maps u hu)
  have bad' := bad.scale 0 hk
  have eq : (labels S.1 t p).image (affine 0 k) = labels D.1 w v := by
    apply eq_of_subset_of_card_le sub
    rw [bad'.n]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map,len])
  rw [eq] at bad'
  apply child w v bad'
  rcases md with z|⟨same,head⟩
  · simp [Guard,z]
  have h := req.scale hk
  rw [eq,List.map_take,left,←List.map_take,head,List.map_take,right,same] at h
  exact h

theorem useLink {S : Region} {next : List Region} {m : Link} {t : ℤ} {p : V}
    (ok : link S next m = true) (all : ∀ D ∈ next, Protected D)
    (bad : Threat (labels S.1 t p))
    (req : Guard (labels S.1 t p) S.2 ((S.1.map (ev t p)).take (front S.2)))
    (h : dot p m.axis=0) : False := by
  cases e : next[m.child]? with
  | none => simp [link,e] at ok
  | some D =>
    have v : fits S D m = true := by simpa [link,e] using ok
    exact move v (all _ (List.mem_of_getElem? e)) bad req h
end Route38
