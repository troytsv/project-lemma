import DuoPassFilm
import CoastPassHSource
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable (s:Bounds a c k m) (h:Field a c k m i t P)
include s h

theorem detach (l:3≤j) (u:j≤m-3) (left:pop P (4*a+1) (4*a+j)%2=0)
    (right:pop P (4*a+k+j+1) (4*a+k+m)%2=0) :
    Answer a c P (4*a-1) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.it;have :=h.hi
  let R:=duo a c P (4*a-1) (3*a+j)
  refine ⟨h.f.haveAt _ (by omega) (by omega),
    ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    FanFifth.splitAll (P:=R) s (CrestPass.kept s.toSize h.room (by omega) (by omega)) l u ?_ ?_ ?_ ?_⟩
  · intro z v;unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  · intro z p
    have :=h.top _ p.1.1;have d:=p.1.2;have b:=p.2
    unfold D at d b;omega
  · rw [popEq (Q:=P) (by intro z b d;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact left
  rw [popEq (Q:=P) (by intro z b d;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact right

theorem tide (ev:pop P (4*a+k+2) (4*a+k+m)%2=1)
    (sep:∀ j,3≤j→j≤m-3→pop P (4*a+1) (4*a+j)%2=1 ∨ pop P (4*a+k+j+1) (4*a+k+m)%2=1) :
    ∃ y,cut a c P (4*a-1) y ∧ Sounding a c k m i (duo a c P (4*a-1) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.il;have :=h.iu;have :=h.ie;have :=h.it;have :=h.hi
  have hi:i≤m-4:=by
    apply Classical.byContradiction;intro b
    rw [popfull (by intro z l u;exact h.belt _ (by omega) (by omega))] at ev
    omega
  obtain ⟨y,py,d⟩ : ∃ y,P y ∧
       (y=5*a+k+t ∧ pop P (4*a+1) (4*a+k+2)%2=1 ∨
        y=4*a+(m+1) ∧ pop P (4*a+1) (4*a+k+2)%2=0):=by
    by_cases e:pop P (4*a+1) (4*a+k+2)%2=1
    · exact ⟨_,h.anchor,.inl ⟨rfl,e⟩⟩
    exact ⟨4*a+(m+1),h.belt _ (by omega) (by omega),.inr ⟨rfl,by omega⟩⟩
  let R:=duo a c P (4*a-1) y
  refine ⟨y,⟨py,by unfold D;omega⟩,CrestPass.kept s.toSize h.room (by omega) (by omega),
    ?_,h.il,hi,h.ie,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z v;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  · intro z l u;exact ⟨⟨h.head _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · exact fun p=>h.miss p.1.1
  · intro z l u;exact ⟨⟨h.belt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z p;have :=h.top _ p.1.1;have b:=p.1.2;have e:=p.2;unfold D at b e;omega
  · rcases d with ⟨b,e⟩|⟨b,e⟩
    · rw [popEq (Q:=P) (by intro z l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
      exact e
    have w:=popDrop (Q:=R) (by omega:4*a+1≤y) (by omega:y<4*a+k+2) py
      (by intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    change pop R _ _ %2=1
    omega
  · rw [popEq (Q:=P) (by intro z l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact ev
  intro j l u
  rw [popEq (Q:=P) (by intro z b d';rw [duo_eq];apply and_iff_left;unfold Gone D;omega),
      popEq (Q:=P) (l:=4*a+k+j+1) (by intro z b d';rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact sep j l u

theorem reply (law:NestLaw a c k m) (early:Early a c k m)
    (ev:pop P (4*a+k+2) (5*a-1)%2=1) : ∃ y,Answer a c P (4*a-1) y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rw [show 5*a-1=4*a+k+m by omega] at ev
  by_cases b:∃ j,3≤j ∧ j≤m-3 ∧ pop P (4*a+1) (4*a+j)%2=0 ∧ pop P (4*a+k+j+1) (4*a+k+m)%2=0
  · obtain ⟨j,l,u,p,q⟩:=b
    exact ⟨_,detach s h l u p q⟩
  obtain ⟨y,p,d⟩:=tide s h ev (by
    intro j l u
    by_cases e:pop P (4*a+1) (4*a+j)%2=1
    · exact .inl e
    exact .inr (by apply Classical.byContradiction;intro v;exact b ⟨j,l,u,by omega,by omega⟩))
  exact ⟨y,h.f.haveAt _ (by omega) (by omega),p,d.loss s law early⟩

#print axioms detach
#print axioms tide
#print axioms reply
end
end Screen.DuoPass.Film.High
