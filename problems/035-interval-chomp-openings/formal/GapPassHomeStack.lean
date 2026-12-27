import GapPassHomeFlat
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shade
open ZeroRead
open ZeroRead.Spur

structure Stack (a c k n i r:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  base:∀ z,z≤k → P (3*a+z)
  absent:¬P (4*a)
  idx:2≤i ∧ i+2≤n ∧ i%2=0
  high:5≤r ∧ r<n ∧ r%2=1
  drop:¬P (3*a+(k+r))
  run:∀ z,r<z → z≤n → P (3*a+(k+z))
  cap:∀ z,P z → z≤4*a+k+1
  miss:¬P (4*a+i)
  head:∀ z,4*a<z → z<4*a+i → P z
  h:hs a P%2=1
  e:pop P (4*a+2) (5*a)%2=0

variable (s:Bounds a c k n) (p:Stack a c k n i r P)
include s p

theorem Stack.two (b:i=2): Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx;have :=p.high
  refine Station.loss s (i:=r) ⟨p.f,by omega,by omega,p.drop,p.run,p.base,
    iff_of_true (p.head _ (by omega) (by omega)) (by omega),?_,?_,?_⟩
  · intro x h l
    have :=p.cap _ h;have :x≠4*a:=fun g=>p.absent (g ▸ h)
    have :x≠4*a+i:=fun g=>p.miss (g ▸ h)
    omega
  · have :=p.h;omega
  have :=p.e
  rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),pop0 (by
    intro z l r g;exact p.miss (by rwa [show 4*a+i=z by omega]))] at this
  omega

theorem Stack.lower (l:4≤i):RailQ a c k n i P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx;have :=p.high
  refine ⟨p.f,p.base 0 (by omega),p.base _ (by omega),
    ⟨l,p.idx.2.2,p.base _ (by omega),fun z l r _=>iff_of_true (p.base _ (by omega)) (p.base _ (by omega))⟩,
    p.idx.2.1,⟨0,fun z _ u _=>p.base _ u⟩,p.absent,p.run _ (by omega) (by omega),p.h,p.cap,.inl ?_⟩
  rw [pop0 (by intro z l u g;exact g (p.base _ (by omega)))]

theorem Stack.atLast : Answer a c P (3*a+(k+n)) (4*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx;have :=p.high
  let T:=duo a c P (3*a+(k+n)) (4*a+1)
  have last:=p.run n (by omega) (by omega)
  refine ⟨last,⟨p.head _ (by omega) (by omega),by unfold D;omega⟩,Flat.play s (P:=T)
    ⟨kept s.toSize p.f (by omega) (by omega),
      fun z u=>⟨⟨p.base z u,by unfold D;omega⟩,by unfold D;omega⟩,
      fun g=>g.1.2 (.inl rfl),?_,Narrow.oddPlus (by omega) (by omega) last (by omega) p.h c,?_⟩⟩
  · intro z g l;have :=p.cap _ g.1.1;have :z≠4*a:=fun e=>p.absent (e ▸ g.1.1)
    have :=g.2;unfold D at this;omega
  rw [popEq (Q:=P)]
  · exact p.e
  intro z l u;unfold T duo cut;rw [and_iff_left (by unfold D;omega)]
  exact ⟨fun g=>g.1,fun g=>⟨g,by have :=p.cap _ g;unfold D;omega⟩⟩
#print axioms Stack.two
#print axioms Stack.lower
#print axioms Stack.atLast
end Shade
end
end Screen.DuoPass.Film
