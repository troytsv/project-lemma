import CapSingles

namespace Edge38
open Route7 Route38 Route7.Book Seven Finset Reflection019 Balanced28

private theorem forks {A : Finset ℤ} (bad : Threat A) (force : Split A) :
    ∃ r ∈ A, Shape (A.erase r) := by
  obtain ⟨a,b,x,y,c,d,h,_⟩ := unmarked bad force (S:=∅) (empty_subset _)
    (by simp [excluded]) ∅ (by simp)
  let S := [a,b,x,y,c,d].toFinset
  have le : S.card ≤ 6 := List.toFinset_card_le _
  have outside : ∃ r ∈ A, r ∉ S := by
    by_contra! cover
    have := card_le_card (show A ⊆ S from fun _ hm => cover _ hm)
    have := bad.n
    omega
  obtain ⟨r,hr,out⟩ := outside
  have sub : A.erase r ⊆ A := erase_subset _ _
  have keep (i : ℤ) (hi : i ∈ A) (im : i ∈ S) : i ∈ A.erase r :=
    mem_erase.mpr ⟨fun e => out (e ▸ im),hi⟩
  refine ⟨r,hr,forms (a:=a) (b:=b) (u:=x) (v:=y) (c:=c) (d:=d)
    (by rw [card_erase_of_mem hr,bad.n])
    (fun _ ha _ hb _ hc => bad.ap _ (sub ha) _ (sub hb) _ (sub hc)) ?_⟩
  exact ⟨keep _ h.ha (by simp [S]),keep _ h.hb (by simp [S]),keep _ h.hu (by simp [S]),
    keep _ h.hv (by simp [S]),keep _ h.hc (by simp [S]),keep _ h.hd (by simp [S]),
    h.cd,h.au,h.first,h.second⟩

private theorem broad_impossible {A : Finset ℤ} (bad : Threat A) (force : Split A)
    (p0 : Protected R00) (p1 : Protected R01) (p2 : Protected R02) : False := by
  obtain ⟨r,hr,z,t,x,y,_,shape⟩ := forks bad force
  have fill := insert_erase hr
  have go (T : Chart) (p : V) (hs : Protected (T,1)) (eq : labels T z p = A) : False := by
    apply hs z p
    · exact eq.symm ▸ bad
    · change Split (labels T z p)
      rwa [eq]
  rcases shape with e|e|e <;> rw [e] at fill
  · refine go R00.1 (t,x-z,y-z,r-z) p0 ?_
    rw [← fill]
    ext i
    simp [R00,labels,ev,dot]
    omega
  · refine go R01.1 (t,x-z,y-z,r-z) p1 ?_
    rw [← fill]
    ext i
    simp [R01,labels,ev,dot]
    omega
  · refine go R02.1 (t,x-z,y-z,r-z) p2 ?_
    rw [← fill]
    ext i
    simp [R02,labels,ev,dot]
    omega


private theorem twoMany {A : Finset ℤ} (h : Threat A)
    {u v : ℤ} (hu : u ∈ A) (hv : v ∈ A) (ne : u≠v)
    (f : Colour A {u,v}) (sy : Sync A {u,v}) (high : 2≤(column A u ∩ column A v).card)
    (p3 : Protected (R03.1,4)) (p4 : Protected (R04.1,4)) : False := by
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (column A u ∩ column A v).card by omega)
  obtain ⟨hg,hw⟩ := mem_inter.mp hg
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  obtain ⟨j,hj,eq⟩ := mem_image.mp hw
  let d := j-i
  have rel : v=u+2*d := by unfold d; omega
  have ee := intersection (A:=A) rel
  obtain ⟨num,sh⟩ := Edge38.matching h hu hv ne rel sy (by omega)
  have le : (column A u ∩ column A v).card ≤ 2 := by omega
  have gu := (Edge38.columns h hu hv f).2.2 le
  have gv := (Edge38.columns h hv hu (by rwa [pair_comm])).2.2 (by rw [inter_comm]; exact le)
  have cover : A=insert u (insert v (A \ {u,v})) := by
    ext x
    simp only [mem_insert,mem_singleton,mem_sdiff]
    grind
  have go (T : Chart) (p : V) (t : ℤ) (pro : Protected (T,4)) (B : List ℤ)
      (hb : A \ {u,v}=B.toFinset) (shape : T.map (ev t p) = u::v::B) : False := by
    have set : labels T t p=A := by
      rw [labels,shape,List.toFinset_cons,List.toFinset_cons,← hb,← cover]
    apply pro t p
    · exact set.symm ▸ h
    · change Guard (labels T t p) 4 ((T.map (ev t p)).take (front 4))
      rw [set,shape]
      exact guard_almost gu gv
  rcases sh with ⟨x,y,w,he⟩|⟨x,y,w,he⟩
  · refine go R03.1 (d,y-x,u-x,w-x) x p3 [x,x+d,y,y+d,w] (by rw [he];simp) ?_
    simp [R03,ev,dot]
    omega
  · refine go R04.1 (d,x-(u-d),y-(u-d),w-(u-d)) (u-d) p4 [u-d,v+d,x,y,w]
      (by rw [he];simp) ?_
    simp [R04,ev,dot]
    omega

/-- No assumption on the normalized diameter or which point might be erased. -/
theorem reduce (ready : proven baseCases) {A : Finset ℤ} (h : Threat A) : False := by
  obtain ⟨r,d1⟩ := halves ready
  obtain ⟨r,d0⟩ := halves r
  obtain ⟨r,s1⟩ := halves r
  obtain ⟨base,s0⟩ := halves r
  obtain ⟨E,sub,lo,hi,col,syn⟩ := Seven.parity_split A h.n
  have poss : E.card=1 ∨ E.card=2 ∨ E.card=3 := by omega
  rcases poss with s|s|s
  · obtain ⟨u,hu⟩ := card_eq_one.mp s
    rw [hu] at sub col
    have ha := sub (mem_singleton_self u)
    exact oneClass h ha (lonely h ha col) s0 s1
  · obtain ⟨u,v,ne,e⟩ := card_eq_two.mp s
    rw [e] at sub col syn
    have hu := sub (mem_insert_self _ _)
    have hv := sub (mem_insert_of_mem (mem_singleton_self v))
    by_cases large : 2≤(column A u ∩ column A v).card
    · exact twoMany h hu hv ne col syn large
        (base _ (by simp)) (base _ (by simp))
    obtain ⟨count,both,_⟩ := Edge38.columns h hu hv col
    have swapped := (Edge38.columns h hv hu (by rwa [pair_comm])).2.1
      (by rw [inter_comm]; omega)
    exact twoFull h hu hv ne (both (by omega)) swapped count d0 d1
  · exact broad_impossible h ⟨E,sub,col,s⟩
      (base _ (by simp)) (base _ (by simp)) (base _ (by simp))

end Edge38
