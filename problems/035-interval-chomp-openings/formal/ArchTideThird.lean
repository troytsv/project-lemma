import ArchTideShelf
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Tide
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
theorem Shelf.third (s : Size a c k n) (h : Shelf a c k n P)
    (_p : P x) (l : 3*a+2≤x) (r : x+1<4*a)
    (e : ∃ i, 3*a+(n-2)≤i ∧ i≤3*a+k ∧ P i ∧ i≠x) :
    Pier a c k n (fun y=>cut a c P x y ∧ y<4*a) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have b:=h.toReady.keep s (by omega : 2*a≤x)
  refine ⟨⟨⟨fun y t=>b.ok.1 _ t.1,?_⟩,
    fun y m t=>⟨b.gen y m t,by omega⟩⟩,?_,
    fun y m t=>⟨⟨h.row y m t,by unfold D;omega⟩,by omega⟩,
    fun t=>h.hole t.1.1,
    ⟨⟨h.start _ (by omega) (by omega),by unfold D;omega⟩,by omega⟩,
    ⟨⟨h.start _ (by omega) (by omega),by unfold D;omega⟩,by omega⟩,?_⟩
  · intro y t j u w i;exact ⟨b.ok.2 _ t.1 j u w i,Nat.lt_of_le_of_lt w t.2⟩
  · intro y t;have :=h.bound y t.1.1;have :=t.2;omega
  obtain ⟨i,g,d,q,w⟩:=e
  exact Nat.pos_of_ne_zero fun z=>Rim.popVoid z g (by omega) ⟨⟨q,by unfold D;omega⟩,by omega⟩

theorem Shelf.cross (s : Size a c k n) (v : Portable a c k n) (h : Shelf a c k n P)
    (q : pop P (3*a) (4*a)%2=0) :
    goodAt a c off P (3*a+(n-1)) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  let x:=3*a+(n-1)
  have p:P x:=h.start _ (by omega) (by omega)
  have g:=h.third s p (by omega) (by omega) ⟨3*a+(n-2),by omega,by omega,
    h.start _ (by omega) (by omega),by omega⟩
  have e : (fun y=>cut a c P x y ∧ y<4*a)=cut a c P x := by
    funext y;apply propext;apply and_iff_left_of_imp
    intro d;have :=h.bound y d.1;exact Nat.lt_of_not_ge fun r=>d.2 (by unfold D;omega)
  rw [e] at g
  have t:=popDrop (Q:=cut a c P x) (by omega : 3*a≤x) (by omega : x<4*a) p (by
    intro i b w;unfold cut D;apply and_congr_right;intro;omega)
  have z:pop (cut a c P x) (3*a) (4*a)%2=1:=by omega
  exact ⟨p,g.loss s v z⟩

theorem Deep.third (s : Size a c k n) (v : Portable a c k n) (h : Deep a c k n P)
    (p : P x) (l : 3*a+2≤x) (r : x+1<4*a) (w : x≠3*a+(n-1)) :
    Answer a c P x (3*a+(n-1)) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  let y:=3*a+(n-1)
  have g:cut a c P x y:=⟨h.start _ (by omega) (by omega),by unfold D;omega⟩
  let Q:=duo a c P x y
  have l₁:∀ i, Q i → i+1<4*a:=by
    intro i p;have :=h.bound _ p.1.1;have :=p.2;unfold D at this;omega
  have e:∃ i, 3*a+(n-2)≤i ∧ i≤3*a+k ∧ Q i := by
    by_cases b:x=3*a+n
    · exact ⟨3*a+(n-2),by omega,by omega,⟨h.allQ _ (by omega) (by omega),by unfold D;omega⟩,
        by unfold D;omega⟩
    exact ⟨3*a+n,by omega,by omega,⟨h.allQ _ (by omega) (by omega),by unfold D;omega⟩,
      by unfold D;omega⟩
  have t:=popDrop (Q:=cut a c P x) (by omega : 3*a≤x) (by omega : x<4*a) p (by
    intro i b w;unfold cut D;apply and_congr_right;intro;omega)
  have z:=popDrop (Q:=Q) (by omega : 3*a≤y) (by omega : y<4*a) g (by
    intro i b w;unfold Q duo;apply and_congr_right;intro;unfold D;omega)
  have c₁:=h.odd
  refine ⟨p,g,Pier.loss s v (P:=Q) ⟨(h.toReady.keep s (by omega)).keep s (by omega),l₁,
    fun i b w=>⟨⟨h.row _ b w,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>h.hole p.1.1,
    ⟨⟨h.start _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨h.start _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,?_⟩ (by omega)⟩
  obtain ⟨i,u,b,d⟩:=e
  exact Nat.pos_of_ne_zero fun z=>Rim.popVoid z u (by omega) d
#print axioms Shelf.cross
#print axioms Deep.third
end Tide
end
end Current.Wide.Arch

