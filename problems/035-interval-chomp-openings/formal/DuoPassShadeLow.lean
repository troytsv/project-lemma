import DuoPassShade
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Shade
variable (s:Bounds a c k m) (h:Shade a c k P)
include s h


theorem left (l:2≤j) (u:j≤m) (e:pop P (4*a+2) (4*a+j)%2=0) :
    Answer a c P (3*a+j) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have r:=h.full j (by omega)
  have t:=h.full (m+1) (by omega)
  let R:=duo a c P (3*a+j) (3*a+(m+1))
  refine ⟨r,⟨t,by unfold D;omega⟩,?_⟩
  refine xEven (P:=R) s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.full 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨h.full _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (Narrow.two (by omega) (by omega) (by omega) (by omega) r t (by omega) h.even c) ?_
  · intro z t;have :=h.cap _ t.1.1;have g:=t.1.2;have d:=t.2;unfold D at g d;omega
  · rw [Gap.add R (by omega : 4*a+2≤4*a+j) (by omega),
        pop0 (l:=4*a+j) (by intro z l u p;have :=p.1.2;unfold D at this;omega),Nat.add_zero,
        popEq (Q:=P) (by intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact e
  apply maxTwo (i:=m+1) (j:=m+1)
  intro z l u t;by_cases e : z=m+1
  · exact .inl e
  exact False.elim (t ⟨⟨h.full _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem tail (l:3≤j) (u:j≤m) (e:pop P (4*a+k+j+1) (5*a)%2=0) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  rintro ⟨p,d⟩
  apply (h.right s l (by omega) p ?_).reject ⟨p,d⟩
  rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
    pop0 (by intro z l u t;exact t.2 (by unfold D;omega)),Nat.zero_add,
    popEq (Q:=P) (by intro z l u;exact and_iff_left (by unfold D;omega))]
  exact e

theorem odd (two:P (4*a+2)) (l:3≤j) (u:j≤m)
    (left:pop P (4*a+2) (4*a+j)%2=1) (right:pop P (4*a+k+j+1) (5*a)%2=1) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  rintro ⟨p,g⟩
  let T:=cut a c P (3*a+j)
  have f:Room a c (3*a) T:=⟨h.f.toReady.keep s.toSize (by omega),
    fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
  have r:Islands.Odd a c k m T:=by
    refine ⟨⟨f,⟨h.full 0 (by omega),by unfold D;omega⟩,⟨h.full _ (by omega),by unfold D;omega⟩,?_,
      j,by omega,u,fun q=>q.2 (.inl rfl)⟩,
      ⟨2,by omega,by omega,rfl,⟨two,by unfold D;omega⟩,by intros;omega⟩,?_,?_⟩
    · intro z q;have :=h.cap _ q.1;have :=q.2;unfold D at this;unfold Narrow.segment;omega
    · rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
        pop0 (l:=4*a+j) (by intro z l u p;have :=p.2;unfold D at this;omega),Nat.add_zero,
        popEq (Q:=P) (by intro z l u;exact and_iff_left (by unfold D;omega))]
      exact left
    change ys a k (cut a c P (3*a+j))%2=1; rw [leftTail s P (by omega) u];exact right
  have e:=h.even;unfold hs at e
  have t:=toggle (a:=a) (by omega) (by omega) p c
  obtain ⟨y,l,u,q,v,z⟩:=r.play s (by unfold T;omega)
  apply (Interval.recursion.mp g).2
  refine ⟨y,q,v.loss s (pureY s) ?_ ?_⟩
  · have d:=toggle (a:=a) (by omega) u q c;unfold T at *;omega
  rcases z with z|z
  · exact .inl z
  exact .inr fun _ l u=>Islands.down s v.f z (by omega) (by unfold D;omega)

end Shade
#print axioms Shade.odd
end
end Screen.DuoPass.Film
