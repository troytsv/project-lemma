import CapMarks
import CapRows

namespace Route38
open Seven Finset Reflection019 Route7 Edge38

theorem injective {T : Chart} {t : ℤ} {p : V} (size : T.length=7)
    (bad : Threat (labels T t p)) : Set.InjOn (ev t p) (T.toFinset : Set V) := by
  have n := bad.n
  rw [labels_eq] at n
  apply card_image_iff.mp
  apply le_antisymm card_image_le
  exact (List.toFinset_card_le T).trans_eq (size.trans n.symm)

theorem block {T F : Chart} {t : ℤ} {p : V}
    (force : ∀ r ∈ blockers T F, dot p r=0 → r=O)
    (gate : O ∉ blockers T F) : excluded (labels T t p) (labels F t p) := by
  intro a ha b hb c hc d hd e
  by_contra ne
  obtain ⟨i,hi,rfl⟩ := recover ha
  obtain ⟨j,hj,rfl⟩ := recover hb
  obtain ⟨x,hx,rfl⟩ := recover hc
  obtain ⟨y,hy,rfl⟩ := recover hd
  have diff : i≠j := by rintro rfl; omega
  have step (a b c d : V) (h : (a,b) ∈ ordered T) (k : (c,d) ∈ pairs F)
      (e : 2*ev t p a-ev t p c=2*ev t p b-ev t p d) : False := by
    have mem : row ((a,b),(c,d)) ∈ blockers T F :=
      List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,k,rfl⟩⟩
    have z := force _ mem (by
      simp only [row,Route7.diff,dot_minus,dot_times]
      unfold ev at e
      omega)
    exact gate (z ▸ mem)
  rcases orient hx hy (show x≠y from fun eq => ne (congrArg _ eq)) with q|q
  · exact step _ _ _ _ (incident hi hj diff).1 q e
  · exact step _ _ _ _ (incident hj hi diff.symm).1 q e.symm

private theorem equalSums {T : Chart} {p : V}
    (force : ∀ r ∈ demandRows T, dot p r=0 → r=O) {u v : V} (hu : u ∈ sums T)
    (hv : v ∈ sums T) (he : dot p u=dot p v) : u=v := by
  have suc (a b : V) (h : (a,b) ∈ pairs (sums T)) (eq : dot p a = dot p b) : a=b := by
    have z := force (diff (a,b)) (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩))
      (by simp [diff,eq])
    simpa [diff,minus,O,Prod.ext_iff,sub_eq_zero] using z
  by_contra ne
  exact ne ((orient hu hv ne).elim (fun h => suc _ _ h he) (fun h => (suc _ _ h he.symm).symm))

private theorem marked {T : Chart} {t : ℤ} {p a b c d : V}
    (force : ∀ r ∈ demandRows T, dot p r=0 → r=O)
    (hab : (a,b) ∈ extras (ordered T)) (hcd : (c,d) ∈ pairs T)
    (he : 2*ev t p a-ev t p c=2*ev t p b-ev t p d) :
    Seven.mark (ev t p a) (ev t p b) (ev t p c) (ev t p d) ∈
      ((marks T).map (paint (ev t p))).toFinset := by
  let e := ((a,b),(c,d))
  have mem : e ∈ events T := List.mem_flatMap.mpr ⟨_,hab,List.mem_map.mpr ⟨_,hcd,rfl⟩⟩
  have hz : row e = O := force _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩)) (by
    simp only [e,row,diff,dot_minus,dot_times]
    unfold ev at he
    omega)
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨e,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr hz⟩,rfl⟩)

theorem rows_forced {T F : Chart} {t : ℤ} {p : V}
    (size : T.length=7) (bad : Threat (labels T t p))
    (hc : Split (labels T t p)) (gateOK : broad T F = true) :
    ∃ r ∈ broadRows T F, r ≠ O ∧ dot p r = 0 := by
  by_contra! fail
  have hf := bad.ap
  simp only [broad,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq,
    Bool.or_eq_true] at gateOK
  obtain ⟨⟨⟨sub,nodup⟩,count⟩,empty⟩ := gateOK
  have fresh : excluded (labels T t p) (labels F t p) := by
    have absent : O ∉ blockers T F := by simpa using empty
    apply block _ absent
    intro r hr he
    by_contra ne
    exact fail r (List.mem_append_right _ hr) ne he
  have force : ∀ r ∈ demandRows T, dot p r=0 → r=O := by
    intro r hr he
    by_contra ne
    exact fail r (List.mem_append_left _ hr) ne he
  have sub' : F.toFinset ⊆ T.toFinset := fun _ hx =>
    List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp hx))
  have le : labels F t p ⊆ labels T t p := by
    rw [labels_eq,labels_eq]
    exact image_mono _ sub'
  have cnt : (labels F t p).card = F.length := by
    rw [labels_eq,card_image_of_injOn ((injective size bad).mono sub'),List.toFinset_card_of_nodup nodup]
  let f := ev t p
  let D := ((marks T).map (paint f)).toFinset
  have sm : D.card ≤ (marks T).length :=
    (List.toFinset_card_le _).trans (by rw [List.length_map])
  have sizes : D.card≤1 ∨ D.card+1≤(labels F t p).card := by omega
  obtain ⟨a,b,x,y,c,d,h,ha0,hx0⟩ := unmarked bad hc le fresh D sizes
  obtain ⟨ha,hb,hx,hy,hc,hd,cd,ax,eq1,eq2⟩ := h
  have ay : a ≠ y := by
    intro h
    have e := hf x hx a ha b hb (by omega)
    omega
  have bx : b ≠ x := by
    intro h
    have e := hf a ha b hb y hy (by omega)
    omega
  obtain ⟨i,hi,rfl⟩ := recover ha
  obtain ⟨j,hj,rfl⟩ := recover hb
  obtain ⟨k,hk,rfl⟩ := recover hx
  obtain ⟨l,hl,rfl⟩ := recover hy
  obtain ⟨m,hm,rfl⟩ := recover hc
  obtain ⟨n,hn,rfl⟩ := recover hd
  have hij : i ≠ j := by rintro rfl; omega
  have hkl : k ≠ l := by rintro rfl; omega
  have hsum : plus i l = plus j k := by
    apply equalSums force (incident hi hl (fun h => ay (congrArg f h))).2
      (incident hj hk (fun h => bx (congrArg f h))).2
    rw [dot_plus,dot_plus]
    unfold ev at eq1 eq2
    omega
  simp only [plus,Prod.mk.injEq] at hsum
  rcases orient hm hn (fun h => cd (congrArg f h)) with mn|nm
  · have de : diff (i,j) = diff (k,l) := by simp only [diff,minus,Prod.mk.injEq]; omega
    have ne : (i,j) ≠ (k,l) := fun h => ax (congrArg f (Prod.mk.inj h).1)
    rcases duplicate (incident hi hj hij).1 (incident hk hl hkl).1 ne de with r|r
    · exact ha0 (marked force r mn eq1)
    · exact hx0 (marked force r mn eq2)
  · have de : diff (j,i) = diff (l,k) := by simp only [diff,minus,Prod.mk.injEq]; omega
    have ne : (j,i) ≠ (l,k) := fun h => ax (congrArg f (Prod.mk.inj h).2)
    rcases duplicate (incident hj hi hij.symm).1 (incident hl hk hkl.symm).1 ne de with r|r
    · have hh := marked force r nm eq1.symm
      rw [mark_rev] at hh
      exact ha0 hh
    · have hh := marked force r nm eq2.symm
      rw [mark_rev] at hh
      exact hx0 hh

end Route38
