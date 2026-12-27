import LastReefFlat
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem counters (e:Edge a c m) :
    Counters a c (play a m) (Flat a c m) (down m) (up m) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  refine ⟨fun _ p=>full p.head p.pin,?_,?_⟩
  · intro P p x g
    obtain ⟨l,d⟩:=p.only e g
    refine ⟨p.keep e l d,?_⟩
    by_cases b:x<6*m-2
    · have :=Flat.takeLower e l b g.1;omega
    have :=(p.takeUpper e (by omega) g.1).1;omega
  intro P p o
  by_cases d:down m P%2=1
  · obtain ⟨x,b,l,u,g,z⟩:=p.choose e d
    have :=Flat.takeLower e l u b
    exact ⟨x,b,p.keep e l g,by omega,by omega⟩
  obtain ⟨x,l,u,b⟩:=popPoint (show up m P≠0 by omega)
  have :=p.takeUpper e l b
  exact ⟨x,b,p.keep e (by omega) (by omega),by omega,by omega⟩

theorem Flat.out (e:Edge a c m) (p:Flat a c m P) (r:countR m P=3)
    (o:countB a m P%2=0) : ¬Loss a c (play a m) P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  intro g
  have t:=((counters e).loss p ⟨_,p.empty⟩).mp g
  have n:pop P (2*m+2) a=1:=by
    apply popSingle (by omega) (by omega) p.pin
    intro z l u h;have :=p.f.1 z h;unfold coast at this;omega
  unfold up down at t
  rw [Gap.add _ (j:=2*m+2) (by omega) (by omega),Gap.add _ (l:=2*m+2) (j:=a) (by omega) (by omega)] at t
  unfold countB at o;unfold countR at r
  rw [Gap.add _ (j:=6*m-2) (by omega) (by omega)] at o
  omega

#print axioms Flat.out
end
end EvenG.LastFront.Reef
