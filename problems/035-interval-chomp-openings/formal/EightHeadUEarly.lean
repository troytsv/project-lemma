import EightHeadChain
import TinyEightRegular
namespace Interval.Eight.River
open Chain Cube
variable {a g j y : Nat} {P : Board}

theorem ordinary (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (l:14≤j) (u:j≤a-g) (e:j%2=1)
    (full:∀ z,z<a+j→P z) (L:6≤y) (U:y+7≤j) :
    ¬goodAt a 8 (Regular.mark a g) P (a+y) := by
  let Q:=duo a 8 P (a+y) j
  have roof:∀ z,Q z→z<a+j:=by
    intro z p;unfold Q duo cut D at p;omega
  have low (z) (h:z<a+j): Q z↔z≠a+y∧z≠j:=by
    rw [show Q z↔P z ∧ ¬D a 8 (a+y) z ∧ ¬D a 8 j z from and_assoc,
      and_iff_right (full _ h)];unfold D;omega
  have cnt:=popDrop (Q:=Q) (P:=P) (show a≤a+y by omega) (show a+y<a+j by omega)
    (full _ (by omega)) (by
      intro z b d;rw [low z d,and_iff_right (full _ d)];omega)
  rw [popfull (P:=P) (by intro z _ d;exact full z d)] at cnt
  intro p
  refine (recursion.mp p.2).2 ⟨j,⟨full _ (by omega),by unfold D;omega⟩,?_⟩
  refine Regular.lower lo o (j:=j) (P:=Q) ⟨⟨⟨hg,l,u,?_⟩,fun z b=>Or.inl (roof z b),by omega⟩,?_⟩ roof
  · intro z b;rw [low _ (by omega),and_iff_right (by omega)]
  intro i b;rw [low _ (by omega)];omega

theorem wide (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (full:∀ z,z<a+(a-g)→P z) (L:6≤y) (U:y≤a-11) :
    ¬goodAt a 8 (Regular.mark a g) P (a+y) :=
  ordinary lo o hg (j:=a-4) (by omega) (by omega) (by omega)
    (fun z b=>full z (by omega)) L (by omega)

theorem small (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (full:∀ z,z<a+15→P z) (l:y=6∨y=7) :
    ¬goodAt a 8 (Regular.mark a g) P (a+y) :=
  ordinary lo o hg (j:=15) (by omega) (by omega) (by decide) full (by omega) (by omega)

def tag (y:Nat) := 2^19-1-2^(13+y)
theorem lowBits (hg:g=3∨g=4) (l:y=0∨y=2∨y=4) :
    (tag y < 2^19 ∧ (∀ i:Fin 19, (tag y).testBit i.val ↔ i.val≠13+y)) ∧
    (stable g 1 1 0).testBit (tag y/64) := by
  rcases hg with rfl|rfl <;>rcases l with rfl|rfl|rfl <;>decide +kernel

theorem denial (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (f:Front a 8 allPts 0 P) (full:∀ z,z<a+13→P z) (l:y=0∨y=2∨y=4) :
    ¬goodAt a 8 (Regular.mark a g) P (a+y) := by
  let Q:=duo a 8 P (a+y) 13
  have roof:∀ z,Q z→z<a+13:=by
    intro z p;unfold Q duo cut D at p;omega
  have low (z) (h:z<a+13): Q z↔z≠a+y∧z≠13:=by
    rw [show Q z↔P z ∧ ¬D a 8 (a+y) z ∧ ¬D a 8 13 z from and_assoc,
      and_iff_right (full _ h)];unfold D;omega
  have cnt:=popDrop (Q:=Q) (P:=P) (show 6≤13 by decide) (show 13<a-7 by omega)
    (full _ (by omega)) (by
      intro z _ d;rw [low z (by omega),and_iff_right (full z (by omega))];omega)
  rw [popfull (P:=P) (by intro z _ d;exact full z (by omega))] at cnt
  have cnt2:pop Q (a+6) (2*a-7)=7:=by
    rw [Rim.popAdd Q (show a+6≤a+13 by omega) (show a+13≤2*a-7 by omega),
      popfull (by intro z b d;rw [low z d];omega),
      show pop Q (a+13) (2*a-7)=0 by
        apply Classical.byContradiction;intro e
        obtain ⟨z,b,_,p⟩:=popPoint e
        have:=roof _ p;omega]
    omega
  have many:4≤west a g Q:=by
    apply Nat.le_trans _ (monoPop _ (show 10≤edge a g by unfold edge;split<;>omega))
    rw [popfull (by intro z b d;rw [low z (by omega)];omega)];decide
  obtain ⟨⟨t,h⟩,yes⟩:=lowBits hg l
  have view:View a Q (tag y):=by
    refine ⟨t,?_⟩
    intro i b
    rw [h ⟨i,b⟩,low _ (by unfold cell;split<;>omega)]
    dsimp only;unfold cell;split <;> omega
  have first:First a Q (a+6):=by
    refine Or.inr ⟨by omega,by omega,?_,by intros;omega⟩
    rw [low _ (by omega)];omega
  intro p
  refine (recursion.mp p.2).2 ⟨13,⟨full _ (by omega),by unfold D;omega⟩,?_⟩
  have fg:Front a 8 allPts 0 Q:=(f.cutAt (x:=a+y) (by omega)).cutAt (x:=13) (by omega)
  apply (major lo hg fg (by
    intro z b;rw [low _ (by omega)];omega) (fun z p=>by have:=roof _ p;omega) view first many).mpr
  rw [show pop Q 6 (a-7)%2=1 by omega,stock,cnt2,show (a+6-a)%2=0 by omega]
  exact yes

#print axioms wide
#print axioms small
#print axioms denial
end Interval.Eight.River

