import CrestPassFilmH
import DuoPassFilmHop
import CrestPassFilmPlay
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast Layers
open FifthHigh Narrow.Shore Middle
variable {a c k m i j t x y z : Nat} {P : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

namespace Field

theorem cutDesk (s:Bounds a c k m) (h:Field a c k m 2 t P) (x:Nat)
    (l:4*a+t≤x) (u:x≤4*a+k+t)
    (w:¬goodAt a c off (duo a c P x (5*a)) (4*a-1)) :
    Loss a c off (duo a c P x (5*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.lo;have :=h.hi
  let R:=duo a c P x (5*a)
  have cap(z) (q:R z) : z≤5*a+1:=by
    have :=h.top z q.1.1;have g:=q.1.2;unfold D at g;omega
  have f:Room a c (4*a+1) R:=⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have sk:Skin a c k m R:=⟨⟨f,fun z p l=>by have :=cap z p;omega⟩,
    ⟨⟨h.head _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
    fun q=>h.miss q.1.1,⟨⟨h.b,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have band (z) (v:4*a+m+1≤z) (b:z≤4*a+k+5) (d:z≠x) : R z :=
    ⟨⟨h.belt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have free:=budget (P:=R) (x:=x) s (by intro z l u d;exact band _ l (by omega) d)
  have odd : pop R (4*a+3) (5*a)%2=1 := by
    have e : pop R (4*a+1) (5*a)%2=0:=h.post s l u
    have g : pop R (4*a+1) (4*a+3)=1:=by
      refine popSingle (by omega) (by omega) sk.head ?_
      intro z l u p;by_cases b:z=4*a+2
      · subst z;exact False.elim (sk.miss p)
      omega
    rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),g] at e;omega
  have q:Middle.Deck a c k m R:=⟨sk,fun q=>q.2 (.inl rfl),cap,odd,by omega⟩
  exact q.film (z:=x) s (FanFifth.forkLaw s) (fun p=>h.extra rfl p.1.1) w free
    (fun j l u d=>band _ (by omega) (by omega) d)

theorem edgeLeft (s:Bounds a c k m) (h:Field a c k m 2 t P) (x:Nat)
    (l:4*a+t≤x) (u:x≤4*a+k+t) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.lo;have :=h.hi
  rintro ⟨p,w⟩
  let R:=cut a c P x
  let T:=duo a c P x (5*a)
  have g:R (5*a):=⟨h.b0,by unfold D;omega⟩
  have low:¬goodAt a c off T (4*a-1):=by
    rintro ⟨q,t⟩
    have eq:cut a c R (4*a-1)=cut a c T (4*a-1):=by
      funext z;apply propext
      refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
      have b:=p.2;have v:=p.1.2;have :=h.top _ p.1.1;unfold D at b v ⊢;omega
    exact (Interval.recursion.mp w).2 ⟨_,q.1,show Loss a c off (cut a c R (4*a-1)) by rwa [eq]⟩
  exact (Interval.recursion.mp w).2 ⟨_,g,h.cutDesk s x l u low⟩

#print axioms cutDesk
#print axioms edgeLeft
end Field

end Screen.DuoPass.Film
