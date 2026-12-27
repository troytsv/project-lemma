import DuoPassFilmRound
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle


def Hop (a k m t x : Nat) := (x=4*a+m+1 ∨ x=4*a+k+2) ∧ 4*a+t≤x ∧ x≤4*a+k+t

namespace Field
variable (s : Bounds a c k m) (h : Field a c k m i t P)
include s h

theorem post (l : 4*a+t≤x) (u : x≤4*a+k+t) :
    pop (duo a c P x (5*a)) (4*a+1) (5*a) %2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.hi;have :=h.lo
  have r:=popDrop (Q:=duo a c P x (5*a)) (by omega:4*a+1≤x) (by omega:x<5*a)
    (h.belt _ l u) (by
      intro z g d;rw [duo_eq];exact and_congr_right fun _=>by unfold Gone D;omega)
  have :=h.parity;omega

theorem hop : ∃ x, Hop a k m t x ∧ pop (duo a c P x (5*a)) (4*a+k+2) (5*a-1)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.lo;have :=h.hi
  by_cases e : pop P (4*a+k+2) (5*a-1)%2=0
  · refine ⟨4*a+m+1,by unfold Hop;omega,?_⟩
    rw [popEq (Q:=P) (by intro z l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact e
  refine ⟨4*a+k+2,by unfold Hop;omega,?_⟩
  have r:=popDrop (Q:=duo a c P (4*a+k+2) (5*a)) (Nat.le_refl _) (by omega:4*a+k+2<5*a-1)
    (h.belt _ (by omega) (by omega)) (by
      intro z g d;rw [duo_eq];exact and_congr_right fun _=>by unfold Gone D;omega)
  omega

theorem round (w:4≤i) (b:Hop a k m t x)
    (e:pop (duo a c P x (5*a)) (4*a+k+2) (5*a-1)%2=0) :
    Round a c k m i (duo a c P x (5*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.lo;have :=h.hi;have :=h.it
  have aux:=h.post s b.2.1 b.2.2
  unfold Hop at b
  have top (z) (p:duo a c P x (5*a) z) : z<5*a+i := by
    have :=h.top z p.1.1;have :=p.1.2;unfold D at this;omega
  refine ⟨⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩,h.il,h.iu,h.ie,
      fun _ l u=>⟨⟨h.head _ l u,by unfold D;omega⟩,by unfold D;omega⟩,
      fun p=>h.miss p.1.1,⟨⟨h.mid,by unfold D;omega⟩,by unfold D;omega⟩,
      fun _ l u=>⟨⟨h.fills _ l u,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨h.b,by unfold D;omega⟩,by unfold D;omega⟩,?_,fun _ p=>.inl (top _ p)⟩,
      w,top,fun p=>p.2 (.inl rfl),aux,e⟩
  intro z l u g;rw [duo_eq,duo_eq,h.twins _ l u g]
  exact and_congr_right fun _=>by unfold Gone D;omega

theorem lowB (w:4≤i) (d:GapLaw a c k m) : ¬goodAt a c off P (5*a) := by
  have :=s.sum;have :=s.offset;have :=h.lo;have :=h.hi
  obtain ⟨x,b,e⟩:=h.hop s
  have p:=h.belt _ b.2.1 b.2.2
  have :=b.2.2
  have g:Answer a c P x (5*a):=⟨p,⟨h.b0,by have :=b.2.1;unfold D;omega⟩,(h.round s w b e).loss s d⟩
  exact (g.flip (by unfold D;omega)).reject

theorem strip (w:4≤i) (l:4*a+t≤x) (u:x≤4*a+k+t) : Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=h.hi;have :=h.it;have :=h.lo
  apply h.toBase.one s w (by omega) (by omega) (h.belt x l u)
  · intro z p v;have :=h.top z p;unfold D;omega
  rw [grow _ (by omega),bit1 h.b0];have :=h.parity;omega

end Field
#print axioms Field.lowB
#print axioms Field.strip
end
end Screen.DuoPass.Film
