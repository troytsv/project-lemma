module

public import Proof.Window

@[expose] public section

namespace Thin
open Site Zebra

/-- A full strip with a left contact and a cut on its extreme row.
    The cut can include the contact mark, but cannot remove its auxiliary. -/
def EndBand (r n a x d : Nat) : Prop :=
  ∃ (A : Trace Site) (i k l y : Nat), Strip r a 0 n r A ∧
    A.Edge (mark i 0) (aux k r) ∧
    A.Link (mark (a*r) x) (aux l y) (mark (a*r) (x+d)) ∧ (k ≠ l ∨ r ≠ y)

private theorem draw_end {r n a x d : Nat} (ha : a<2) (H : EndBand r n a x d) :
    ∃ (P : Trace Point) (u v e : Point), Front r n a P ∧
      Boundary r a u v ∧ P.Edge u v ∧ P.Link (r+a*r,x) e (r+a*r,x+d) ∧
      u ≠ e ∧ v ≠ e := by
  obtain ⟨A,i,k,l,y,S,t,c,ne⟩ := H
  have inj : ∀ ⦃u v⦄, A.Has u → A.Has v → draw r a u = draw r a v → u = v := by
    intro u v hu hv e
    exact (draw_label (S.inside hu)).symm.trans
      ((congrArg (label r) e).trans (draw_label (S.inside hv)))
  let P := A.map (draw r a) inj
  have bd : Boundary r a (draw r a (mark i 0)) (draw r a (aux k r)) := by
    have hi : i ≤ r := (S.inside t.left).1
    have hk : k < r := (S.inside t.right).1
    refine ⟨rfl,rfl,?_,?_,draw_family ha (S.inside t.left)⟩
    · simp only [Band,draw]; omega
    simp only [Band,draw]
    split <;> omega
  have edge := Trace.map_edge (inj:=inj) t
  have F : Front r n a P := by
    refine ⟨⟨?_,?_⟩,?_,?_,⟨_,_,bd,edge⟩⟩
    · intro z h
      obtain ⟨u,hu,rfl⟩ := Trace.map_has.mp h
      exact draw_inside (S.inside hu)
    · rintro _ _ ⟨i,j,hi,hj,g,rfl,rfl⟩
      have q : A.Edge (A.f i) (A.f j) := ⟨i,j,hi,hj,g,rfl,rfl⟩
      exact draw_jump (S.inside q.left) (S.inside q.right) (S.legal q)
    · intro z h
      obtain ⟨u,hu,rfl⟩ := Trace.map_has.mp h
      exact draw_family ha (S.inside hu)
    intro z hz h b
    unfold Band at h
    rw [family,ite_eq_left h] at b
    refine Trace.map_has.mpr ⟨mark (z.1-r) z.2,
      S.covers _ _ (by omega) (Nat.zero_le _) hz.2 (by omega),?_⟩
    simp only [draw,Nat.add_sub_of_le h.1]
  refine ⟨P,_,_,draw r a (aux l y),F,bd,edge,Trace.map_link (inj:=inj) c,?_,?_⟩
  · intro h
    cases inj t.left c.1.right h
  intro h
  have e := aux.inj (inj t.right c.1.right h)
  exact ne.elim (fun g => g e.1) (fun g => g e.2)

private theorem list_end {r n : Nat} {P : Trace Point} (L : Loop r n P) (h : 3≤P.n) :
    ∃ f : Fin P.n → Cell (3*r+1) n, IsPath (Leap r) f ∧ Closes (Leap r) f ∧ Reads P f := by
  have path : Trail r n P := ⟨L.1,fun _ _ e => L.2 e.edge⟩
  obtain ⟨f,p,v⟩ := read_trail path rfl
  have R : Reads P f := ⟨rfl,v⟩
  have legal : P.Valid true (Jump r) := fun _ _ e => L.2 (Trace.bond_true.mp e)
  exact ⟨f,p,R.closes legal h rfl,R⟩

private theorem list_front {r n a : Nat} {P : Trace Point} (F : Front r n a P) (h : 3≤P.n) :
    ∃ f : Fin P.n → Cell (3*r+1) n, ColourLoop r n a f := by
  obtain ⟨f,p,c,R⟩ := list_end F.loop h
  obtain ⟨u,v,b,e⟩ := F.access
  refine ⟨f,p,c,?_,?_,u,v,b,R.link.mp (Trace.bond_true.mpr e)⟩
  · intro i
    exact F.same (R.has.mpr ⟨i,rfl⟩)
  intro z m t
  obtain ⟨i,g⟩ := R.has.mp (F.full (coords z) (bounded z) m ((name_middle m).trans t))
  exact ⟨i,coords_inj g⟩

private theorem before_peel {P A : Trace Point} {x y : Point}
    (n : A.n+1=P.n) (b : A.first=x) (e : A.last=y) (ne : x≠y) : 3≤P.n := by
  have : 0 ≠ A.n-1 := fun h => ne (b.symm.trans ((congrArg A.f h).trans e))
  omega

/-- Translate the two cut endpoints by the same horizontal distance r+1.
    Joining in opposite orders preserves both contacts, even at unequal lengths. -/
theorem end_seed {r n s d : Nat} (hr : 3 ≤ r) (P : EndBand r n 0 s d)
    (Q : EndBand r n 1 (s+(r+1)) d) : TwoLists r n ∧ ClosedSeed r n := by
  obtain ⟨X,u,v,e,F,b,p,c,ue,ve⟩ := draw_end (by decide) P
  obtain ⟨Y,w,z,h,G,t,q,k,wh,zh⟩ := draw_end (by decide) Q
  obtain ⟨A,na,fa,la,ma,ea⟩ := Trace.peel c.1 c.2.1 c.2.2
  obtain ⟨B,nb,fb,lb,mb,eb⟩ := Trace.peel k.2.1 k.1 (Ne.symm k.2.2)
  obtain ⟨f,C⟩ := list_front F (before_peel na fa la c.2.2)
  obtain ⟨g,D⟩ := list_front G (before_peel nb fb lb (Ne.symm k.2.2))
  constructor
  · intro a ha
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
    · exact ⟨X.n,f,C⟩
    exact ⟨Y.n,g,D⟩
  have apart : A.Apart B := fun j i l =>
    F.apart G (by decide) ((ma j).mp i).1 ((mb j).mp l).1
  let T := A.cat B apart
  have loop : Loop r n T := by
    constructor
    · intro j hj
      rcases (Trace.cat_has apart).mp hj with l | l
      · exact F.loop.1 ((ma j).mp l).1
      exact G.loop.1 ((mb j).mp l).1
    intro i j edge
    change (A.cat B apart).Edge i j at edge
    rw [Trace.cat_edge,fa,la,fb,lb] at edge
    rcases edge with l | l | l | l
    · exact F.loop.2 ((ea i j).mp l).1
    · exact G.loop.2 ((eb i j).mp l).1
    · exact l.use jump_symm (by simp only [Jump,Direct,Nat.zero_mul,Nat.one_mul]; omega)
    exact l.use jump_symm (by simp only [Jump,Direct,Nat.zero_mul,Nat.one_mul]; exact .inl ⟨.inl rfl,.inl trivial⟩)
  have size : T.n+2=2*(r+1)*n := by
    change A.n+B.n+2=_
    rw [← C.sum D (by decide) (by decide) (by decide),← na,← nb]
    omega
  have large : 3≤T.n := by
    have pos := (F.loop.1 p.left).2
    have bound := Nat.mul_le_mul_left (2*(r+1)) (show 1≤n by omega)
    rw [Nat.mul_one,← size] at bound
    omega
  have first : T.Edge u v := (Trace.cat_edge apart).mpr (.inl ((ea u v).mpr ⟨p,ue,ve⟩))
  have second : T.Edge w z :=
    (Trace.cat_edge apart).mpr (.inr (.inl ((eb w z).mpr ⟨q,wh,zh⟩)))
  obtain ⟨j,path,close,R⟩ := list_end loop large
  exact ⟨T.n,j,size,path,close,u,v,w,z,b,R.link.mp (Trace.bond_true.mpr first),
    t,R.link.mp (Trace.bond_true.mpr second)⟩

end Thin
