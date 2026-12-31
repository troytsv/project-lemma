import TracePrescription

/- The mark bound is an input to this file. A twin must match the
   actual letters at both marked positions of the original word. -/
namespace ShortTrace.Shape
set_option autoImplicit false

variable {n q t : Nat} {C : Code n q} {a b c : Fin n} {x u v : Word n q}

structure Setup (C : Code n q) (t : Nat) : Prop where
  len : n = t + 2
  large : 3 ≤ t
  nd : C.Nodup
  rep : Repeated C
  lim : TwoMarks C
  tr : Traces C t

theorem Setup.long (H : Setup C t) : 5 ≤ n := by
  rw [H.len]
  exact Nat.add_le_add_right H.large 2

def Twin (C : Code n q) (x : Word n q) (a b : Fin n) : Prop :=
  ∃ y ∈ C, y ≠ x ∧ y a = x a ∧ y b = x b

abbrev Outside (a b i : Fin n) : Prop := i ≠ a ∧ i ≠ b

def Thin (a b : Fin n) (P : Fin n → Prop) : Prop :=
  ∀ i j, Outside a b i → Outside a b j → P i → P j → i = j

theorem away (long : 5 ≤ n) (L : List (Fin n)) (short : L.length ≤ 4) :
    ∃ r : Fin n, r ∉ L := by
  apply Classical.byContradiction
  intro no
  have sub : List.finRange n ⊆ L := by
    intro i _
    exact Classical.byContradiction (fun hi => no ⟨i,hi⟩)
  have h := (List.nodup_finRange n).length_le_of_subset sub
  rw [List.length_finRange] at h
  omega

theorem beside {P : Fin n → Prop} {i j : Fin n} (few : TwoSlots P)
    (ma : P a) (ia : i ≠ a) (ja : j ≠ a) (mi : P i) (mj : P j) : i = j := by
  obtain ⟨p,l,h⟩ := few
  have ha := h a ma
  have hi := h i mi
  have hj := h j mj
  grind only

theorem private_outside {P : Fin n → Prop} (few : TwoSlots P)
    (ma : P a) (mb : P b) (ab : a ≠ b) (out : Outside a b c) : ¬ P c :=
  fun mc => out.2 (beside few ma out.1 (Ne.symm ab) mc mb)

theorem shared {i : Fin n} (hx : x ∈ C) (ux : u ≠ x) (e : u i = x i) :
    Mark C u i := ⟨x,hx,Ne.symm ux,e.symm⟩

theorem misses {i : Fin n} (hu : u ∈ C) (uv : u ≠ v) (p : ¬ Mark C v i) :
    u i ≠ v i := fun e => p ⟨u,hu,uv,e⟩

theorem place {P : Fin n → Prop} (long : 5 ≤ n) (thin : Thin a b P) :
    ∃ r, Outside a b r ∧ ∀ i, Outside a b i → P i → i = r := by
  by_cases h : ∃ i, Outside a b i ∧ P i
  · obtain ⟨r,hr,pr⟩ := h
    exact ⟨r,hr,fun i hi pi => thin i r hi hr pi pr⟩
  obtain ⟨r,hr⟩ := away long [a,b] (by decide : 2 ≤ 4)
  exact ⟨r,⟨fun e => hr (by simp [e]),fun e => hr (by simp [e])⟩,
    fun i hi pi => False.elim (h ⟨i,hi,pi⟩)⟩

theorem covered {P : Fin n → Prop} {S : List (Fin n)}
    (beyond : ∀ i, Outside a b i → P i → i = c)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : ∀ i, P i → i ∈ S := by
  intro i hi
  by_cases ia : i = a
  · exact ia.symm ▸ ha
  by_cases ib : i = b
  · exact ib.symm ▸ hb
  exact (beyond i ⟨ia,ib⟩ hi).symm ▸ hc

theorem protected_hits {S : List (Fin n)} {g y : Word n q} {i j : Fin n}
    (closed : ∀ r, Mark C y r → r ∈ S)
    (bound : ∀ r ∈ S, y r = g r → r = i ∨ r = j) : Guard C S g y := by
  refine ⟨i,j,?_⟩
  rintro r (⟨hr,e⟩ | ⟨hr,m⟩)
  · exact bound r hr e
  · exact False.elim (hr (closed r m))

/-- In a prescription of repeated cells any match is already a mark. -/
private theorem repeated_guard {S : List (Fin n)} {g y : Word n q}
    (few : TwoSlots (Mark C y))
    (provided : ∀ r ∈ S, ∃ w ∈ C, Mark C w r ∧ w r = g r) : Guard C S g y := by
  obtain ⟨i,j,f⟩ := few
  refine ⟨i,j,?_⟩
  intro r h
  apply f r
  rcases h with ⟨hr,e⟩ | ⟨_,m⟩
  · obtain ⟨w,hw,mw,ew⟩ := provided r hr
    by_cases wy : w = y
    · exact wy ▸ mw
    exact ⟨w,hw,wy,ew.trans e.symm⟩
  · exact m

/-- A twin can supply both letters. Any two other marked positions of
    a word would give four repeated cells with just two suppliers. -/
theorem Setup.thin (H : Setup C t) (hx : x ∈ C) (ab : a ≠ b)
    (tw : Twin C x a b) (y : Word n q) (hy : y ∈ C) : Thin a b (Mark C y) := by
  obtain ⟨p,hp,px,pa,pb⟩ := tw
  intro i j hi hj mi mj
  apply Classical.byContradiction
  intro ij
  have xa : Mark C x a := ⟨p,hp,px,pa⟩
  have xb : Mark C x b := ⟨p,hp,px,pb⟩
  have yx : y ≠ x := fun e => private_outside (H.lim x hx) xa xb ab hi (e ▸ mi)
  let g : Word n q := fun k => if k = a ∨ k = b then x k else y k
  have ga : g a = x a := by simp [g]
  have gb : g b = x b := by simp [g]
  have gi : g i = y i := by simp [g,hi.1,hi.2]
  have gj : g j = y j := by simp [g,hj.1,hj.2]
  have d : [i,j,a,b].Nodup := by simp [ij,hi.1,hi.2,hj.1,hj.2,ab]
  have supplied : ∀ k ∈ [i,j,a,b], ∃ w ∈ [p,y], Mark C w k ∧ w k = g k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with e | e | e | e <;> subst k
    · exact ⟨y,by simp,mi,gi.symm⟩
    · exact ⟨y,by simp,mj,gj.symm⟩
    · exact ⟨p,by simp,shared hx px pa,pa.trans ga.symm⟩
    · exact ⟨p,by simp,shared hx px pb,pb.trans gb.symm⟩
  have other : ∀ w ∈ [p,y], w ∈ C ∧ w ≠ x := by
    intro w hw
    rcases List.mem_cons.mp hw with e | h
    · subst w
      exact ⟨hp,px⟩
    · have e := List.mem_singleton.mp h
      subst w
      exact ⟨hy,yx⟩
  refine Defeat.not_traces (x := x) ?_ H.tr
  refine prescribe H.len H.nd H.rep H.lim hx [i,j,a,b] [p,y] g d (Nat.le_refl 4)
    other ?_ ?_ ⟨a,b,ab,by simp,by simp,ga.symm,gb.symm⟩
  · intro k hk
    obtain ⟨w,hw,_,e⟩ := supplied k hk
    exact ⟨w,hw,e⟩
  · intro w hw
    apply repeated_guard (H.lim w (other w hw).1)
    intro k hk
    obtain ⟨z,hz,m,e⟩ := supplied k hk
    exact ⟨z,(other z hz).1,m,e⟩

/- Choose one position for each of two disjoint sets of exterior marks,
   each of size at most one. If two choices agree, an empty set moves. -/
private theorem two_places {U V : Fin n → Prop} (long : 5 ≤ n)
    (fu : Thin a b U) (fv : Thin a b V)
    (apart : ∀ i, Outside a b i → U i → V i → False) :
    ∃ r s, Outside a b r ∧ Outside a b s ∧ s ≠ r ∧
      (∀ i, Outside a b i → U i → i = s) ∧ (∀ i, Outside a b i → V i → i = r) := by
  obtain ⟨s,hs,cs⟩ := place long fu
  obtain ⟨r,hr,cr⟩ := place long fv
  by_cases e : s = r
  · subst s
    obtain ⟨d,hd⟩ := away long [r,a,b] (by decide : 3 ≤ 4)
    have od : Outside a b d := ⟨fun h => hd (by simp [h]),fun h => hd (by simp [h])⟩
    have dr : d ≠ r := fun h => hd (by simp [h])
    by_cases ur : U r
    · refine ⟨d,r,od,hr,Ne.symm dr,cs,?_⟩
      intro i hi vi
      exact False.elim (apart r hr ur (cr i hi vi ▸ vi))
    · refine ⟨r,d,hr,od,dr,?_,cr⟩
      intro i hi ui
      exact False.elim (ur (cs i hi ui ▸ ui))
  · exact ⟨r,s,hr,hs,e,cs,cr⟩

/-- If the suppliers share no exterior mark, interchange their positions
    so both exterior supplies are private. -/
private theorem split_defeat (H : Setup C t) (hx : x ∈ C) (ab : a ≠ b)
    (hu : u ∈ C) (ux : u ≠ x) (ua : u a = x a) (ub : u b ≠ x b)
    (hv : v ∈ C) (vx : v ≠ x) (vb : v b = x b) (va : v a ≠ x a)
    (apart : ∀ i, Outside a b i → Mark C u i → Mark C v i → False) :
    Defeat C t x := by
  have fu : Thin a b (Mark C u) := fun _ _ hi hj =>
    beside (H.lim u hu) (shared hx ux ua) hi.1 hj.1
  have fv : Thin a b (Mark C v) := fun _ _ hi hj =>
    beside (H.lim v hv) (shared hx vx vb) hi.2 hj.2
  obtain ⟨r,s,hr,hs,sr,cu,cv⟩ := two_places H.long fu fv apart
  have uv : u ≠ v := fun e => ub ((congrFun e b).trans vb)
  have ur : ¬ Mark C u r := fun m => sr (cu r hr m).symm
  have vs : ¬ Mark C v s := fun m => sr (cv s hs m)
  have us := misses hu uv vs
  have vr := misses hv (Ne.symm uv) ur
  let g : Word n q := fun i => if i = r then u i else if i = s then v i else x i
  have ga : g a = x a := by simp [g,Ne.symm hr.1,Ne.symm hs.1]
  have gb : g b = x b := by simp [g,Ne.symm hr.2,Ne.symm hs.2]
  have gr : g r = u r := by simp [g]
  have gs : g s = v s := by simp [g,sr]
  have d : [s,r,a,b].Nodup := by simp [sr,hs.1,hs.2,hr.1,hr.2,ab]
  refine prescribe H.len H.nd H.rep H.lim hx [s,r,a,b] [u,v] g d (Nat.le_refl 4)
    ?_ ?_ ?_ ⟨a,b,ab,by simp,by simp,ga.symm,gb.symm⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with e | e <;> subst y
    · exact ⟨hu,ux⟩
    · exact ⟨hv,vx⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with e | e | e | e <;> subst i
    · exact ⟨v,by simp,gs.symm⟩
    · exact ⟨u,by simp,gr.symm⟩
    · exact ⟨u,by simp,ua.trans ga.symm⟩
    · exact ⟨v,by simp,vb.trans gb.symm⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h <;> subst y
    · refine protected_hits (i := a) (j := r) ?_ ?_
      · exact covered (S := [s,r,a,b]) cu (by simp) (by simp) (by simp)
      · intro k hk e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        grind only
    · refine protected_hits (i := b) (j := s) ?_ ?_
      · exact covered (S := [s,r,a,b]) cv (by simp) (by simp) (by simp)
      · intro k hk e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        grind only

/-- A double without a twin forces an exterior position at which all
    other words are marked. Their letters there need not be equal. -/
private theorem forced (H : Setup C t) (hx : x ∈ C) (ab : a ≠ b)
    (ma : Mark C x a) (mb : Mark C x b) (alone : ¬ Twin C x a b) :
    ∃ c, Outside a b c ∧ ∀ w ∈ C, w ≠ x → Mark C w c := by
  obtain ⟨u,hu,ux,ua⟩ := ma
  obtain ⟨v,hv,vx,vb⟩ := mb
  have nt : ∀ y ∈ C, y ≠ x → y a = x a → y b ≠ x b :=
    fun y hy yx ya yb => alone ⟨y,hy,yx,ya,yb⟩
  have both : ∃ c, Outside a b c ∧ Mark C u c ∧ Mark C v c := by
    apply Classical.byContradiction
    intro no
    have va : v a ≠ x a := fun e => nt v hv vx e vb
    exact (split_defeat H hx ab hu ux ua (nt u hu ux ua) hv vx vb va
      (fun i hi mi mj => no ⟨i,hi,mi,mj⟩)).not_traces H.tr
  obtain ⟨c,hc,uc,vc⟩ := both
  refine ⟨c,hc,?_⟩
  intro w hw wx
  apply Classical.byContradiction
  intro wc
  have d : [c,a,b].Nodup := by simp [hc.1,hc.2,ab]
  exact (common_exterior H.len H.large H.nd H.rep H.lim hx d nt
    hu ux ua uc hv vx vb vc hw wx wc).not_traces H.tr

/-- Switch the outsider to one carrier at d. If it has a twin, x violates
    thinness. Otherwise the second carrier at d needs a third mark. -/
theorem Setup.twin (H : Setup C t) (hx : x ∈ C) (ab : a ≠ b)
    (ma : Mark C x a) (mb : Mark C x b) : Twin C x a b := by
  apply Classical.byContradiction
  intro alone
  obtain ⟨c,hc,allc⟩ := forced H hx ab ma mb alone
  obtain ⟨d,hd⟩ := away H.long [c,a,b] (by decide : 3 ≤ 4)
  have dc : d ≠ c := fun h => hd (by simp [h])
  have od : Outside a b d := ⟨fun h => hd (by simp [h]),fun h => hd (by simp [h])⟩
  have xd := private_outside (H.lim x hx) ma mb ab od
  obtain ⟨w,hw,mw⟩ := H.rep d
  have wx : w ≠ x := fun e => xd (e ▸ mw)
  have wc := allc w hw wx
  have no : ¬ Twin C w c d := by
    intro tw
    exact ab (H.thin hw (Ne.symm dc) tw x hx a b
      ⟨Ne.symm hc.1,Ne.symm od.1⟩ ⟨Ne.symm hc.2,Ne.symm od.2⟩ ma mb)
  obtain ⟨r,hr,allr⟩ := forced H hw (Ne.symm dc) wc mw no
  obtain ⟨v,hv,vw,vd⟩ := mw
  have md := shared hw vw vd
  have vx : v ≠ x := fun e => xd (e ▸ md)
  exact private_outside (H.lim v hv) (allc v hv vx) md (Ne.symm dc) hr (allr v hv vw)

end ShortTrace.Shape
