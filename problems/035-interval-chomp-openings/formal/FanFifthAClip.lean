import FanFifthAEast
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends
namespace Window
variable (s : Bounds a c k m) (h : East a c m P)
include s h

open Layers
theorem East.left : ¬goodAt a c off P (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let R:=cut a c P (4*a+1)
  let F:=clip (5*a+1) R
  have eq (z) (u : z≤5*a) : F z ↔ P z ∧ z≠4*a+1 := by
    exact ⟨fun p=>⟨p.1.1,fun q=>p.1.2 (.inl q.symm)⟩,fun p=>⟨⟨p.1,by have :=p.2;unfold D;omega⟩,by omega⟩⟩
  have lm : Narrow.Shore.Lower a c F := by
    have w :=h.f.toReady.keep s.toSize (by omega : 2*a≤4*a+1)
    refine ⟨⟨⟨⟨fun _ t=>h.f.ok.1 _ t.1.1,?_⟩,fun z l u=>⟨w.gen _ l u,by omega⟩⟩,fun _ l u=>(eq _ (by omega)).mpr ⟨h.f.haveAt _ l (by omega),by omega⟩⟩,
      fun _ l u=>(eq _ (by omega)).mpr ⟨h.f.haveAt _ (by omega) (by omega),by omega⟩,?_⟩
    · rintro y ⟨p,b⟩ x q i d;exact ⟨w.ok.2 y p x q i d,by omega⟩
    intro z p;have t:=p.1.2;have :=p.2;unfold D at t;omega
  have mid : F (4*a+m+1) := (eq _ (by omega)).mpr ⟨h.full _ (by omega) (by omega) (by omega),by omega⟩
  have high (z) (u:z≤4*a) (v : 3*a+m<z) : ¬goodAt a c off F z :=
    lm.exitA s z v u ⟨_,by omega,by omega,mid⟩
  intro ⟨_,r⟩
  have safe : Narrow.Shore.Quiet a c F := by
    intro z u
    by_cases v:3*a+m<z
    · exact high z u v
    have cutEq : cut a c R z=cut a c F z := by
      funext t;apply propext
      refine ⟨fun q=>⟨⟨q.1,?_⟩,q.2⟩,fun q=>⟨q.1.1,q.2⟩⟩
      have :=h.top _ q.1.1;have :=q.1.2;have :=q.2;unfold D at *;omega
    exact fun w=>(recursion.mp r).2 ⟨_,w.1.1,by rw [cutEq];exact w.2⟩
  have p : F (4*a+m) := (eq _ (by omega)).mpr ⟨h.full _ (by omega) (by omega) (by omega),by omega⟩
  have e : pop F (4*a+2) (5*a+1)%2=1 := by
    rw [Rim.popAdd F (by omega : 4*a+2≤4*a+3) (by omega),
      pop0 (by intro z l u q;exact h.two (by rw [show 4*a+2=z by omega];exact q.1.1)),
      grow _ (by omega),bit1 ((eq _ (by omega)).mpr ⟨h.full (5*a) (by omega) (by omega) (by omega),by omega⟩),
      popEq (Q:=P) (l:=4*a+3) (by intro z l u;rw [eq z (by omega),and_iff_left (by omega)])]
    have :=h.count s;omega
  have cutEq : cut a c R (4*a+m)=cut a c F (4*a+m) := by
    funext t;apply propext
    refine ⟨fun q=>⟨⟨q.1,?_⟩,q.2⟩,fun q=>⟨q.1.1,q.2⟩⟩
    have :=h.top _ q.1.1;have :=q.1.2;have :=q.2;unfold D at *;omega
  apply (recursion.mp r).2
  refine ⟨4*a+m,p.1,?_⟩
  change Loss a c off (cut a c R (4*a+m))
  rw [cutEq]
  have g:=lm.shed s (by omega : 4*a<4*a+m)
  refine (g.balance s).mpr ⟨?_,by have :=Narrow.Shore.thin (a:=a) p (by omega) (by omega) c;omega⟩
  intro z u
  by_cases l : z≤3*a+1
  · exact g.low s z l
  by_cases b : 3*a+m<z
  · exact g.exitA s z b u ⟨4*a+m+1,by omega,by omega,mid,by unfold D;omega⟩
  have r : cut a c (cut a c F (4*a+m)) z = cut a c F z := by
    funext t;apply propext
    exact ⟨fun q=>⟨q.1.1,q.2⟩,fun q=>⟨⟨q.1,fun w=>q.2 (by unfold D at *;omega)⟩,q.2⟩⟩
  exact fun q=>safe z u ⟨q.1.1,by rw [←r];exact q.2⟩

#print axioms East.left
end Window
end Ends
end
end Screen.DuoPass.FanFifth
