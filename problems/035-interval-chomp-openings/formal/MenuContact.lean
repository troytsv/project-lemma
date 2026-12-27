import MenuEdges
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}

open Gap
variable {x y z b e : Nat}

theorem Room.noSecond (m : Room a c) (b : i+c≤a) (u : c≤i+1)
    (d : a≤y) (t : y+c≤2*a) (g : a+i≠y) :
    ¬Loss a c off (duo a c (Physical.Board a c) (a+i) y) := by
  have := m.big; have := m.three; have := m.oc; have := m.oa
  obtain ⟨_,s,l⟩ := contact m.reg (whole ..) b
  have v := m.gen (j:=y-a) (by omega)
  rw [show a+(y-a)=y by omega] at v
  have r : cut a c (Physical.Board a c) (a+i) y :=
    ⟨v,by unfold D;omega⟩
  have lp : L a c (duo a c (Physical.Board a c) (a+i) y)+1=a-c := by
    rw [←l]
    exact popDrop d (by omega) r (by
      intro z p q;apply and_congr_right;intro;unfold D;omega)
  have np : N a c (duo a c (Physical.Board a c) (a+i) y)=0 := by
    apply pop0
    intro z p q e
    exact e.1.2 (by unfold D;omega)
  intro e
  rcases (result (s.keep y)).mp e with h|h
  · have := h.1; unfold duo at lp;omega
  have := h.2.1;unfold duo at np;omega

theorem Room.mid (m : Room a c) (t : Answer a c (a+c) y) :
    2*a≤y ∧ y≠3*a := by
  have := m.big;have := m.three
  have w := t.real m.reg (by omega)
  have l := w.1.2
  have := m.kind w.1.1
  have no := m.noSecond (i:=c) (y:=y) (by omega) (by omega)
  have e : a+c≠y ∧ y≠3*a := by unfold D at l;omega
  exact ⟨Nat.le_of_not_gt fun b => no (by omega) (by omega) e.1 w.2,e.2⟩

theorem Room.left (m : Room a c) (t : Answer a c (a+1) y) :
    (a<y ∧ y<a+c-1) ∨ y=3*a := by
  have := m.big;have := m.three;have := m.oa;have := m.oc
  have w := t.real m.reg (by omega)
  have nd := w.1.2
  unfold D at nd
  rcases m.kind w.1.1 with l|h
  · have e : ¬opening a c y := by
      apply Answer.reject (x:=y) (y:=a+1)
      have g := t.2.2
      have swap : remaining a c (remaining a c (S a c) (a+1)) y =
          remaining a c (remaining a c (S a c) y) (a+1) := by
        rw [del m.reg,del m.reg,del m.reg,del m.reg];exact swapped ..
      rw [swap] at g
      refine ⟨by omega,?_,g⟩
      rw [del m.reg]
      exact ⟨(member m.reg _).mpr (by omega),by unfold D;omega⟩
    rw [entire m.reg.1 m.reg.2.1 m.oa m.oc] at e
    left
    refine ⟨by omega,Nat.lt_of_not_ge fun v => ?_⟩
    have g := m.noSecond (i:=y-a) (y:=a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show a+(y-a)=y by omega,swapped] at g
    exact g w.2
  right
  have f := (whole a c (2*a) (Physical.Board a c)).cutAt h
  obtain ⟨_,s,_⟩ := contact (i:=1) m.reg f (by omega)
  have e : Loss a c off (duo a c (Physical.Board a c) (a+1) y) := w.2
  rw [swapped] at e
  have p := (result s).mp e
  have par : M a c (duo a c (Physical.Board a c) y (a+1))%2 =
        N a c (duo a c (Physical.Board a c) y (a+1))%2 := by
    unfold duo
    rcases p with p|p
    · rw [p.2.1,p.2.2.1]
    rw [p.1,p.2.1]
  obtain ⟨z,n,_⟩ := counts (i:=1) (P:=cut a c (Physical.Board a c) y) m.reg (by omega)
  unfold duo at par;rw [z,n] at par
  have q : y=2*a ∨ 3*a-c+2≤y ∧ y≤3*a := by omega
  rcases q with rfl|q
  · rw [pop0 (l:=2*a) (by intro z l u g;exact g.2 (.inl (by omega))),
        popfull (by intro z l u;exact ⟨m.upper (by omega),by unfold D;omega⟩)] at par
    omega
  apply Nat.le_antisymm (by omega)
  apply Nat.le_of_not_gt
  · intro b
    have d := popDrop (P:=Physical.Board a c) (Q:=cut a c (Physical.Board a c) y)
      (l:=3*a-c+1+1) (by omega) b (m.upper h) (by
        intro z l u;apply and_congr_right;intro;unfold D;omega)
    rw [popfull (P:=Physical.Board a c) (by intro z l u;exact m.upper (by omega))] at d
    rw [popfull (l:=2*a) (by intro z l u;exact ⟨m.upper l,by unfold D;omega⟩)] at par
    omega


end
end Twins
