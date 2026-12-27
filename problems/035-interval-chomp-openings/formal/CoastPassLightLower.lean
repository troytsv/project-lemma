import CoastPassLight
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Screen.Coast Screen.Coast.Narrow
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem Foam.restore (s : Bounds a c k m) (h : Foam a c k m j P)
    (i : Nat) (_l : j<i) (_u : i≤m) (p : P (4*a+k+i)) :
    ∀ z, i≤z → z≤k+i → P (3*a+z) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  intro z l u
  have w := (Gap.physicalD s.region).mp (show D a c (3*a+z) (4*a+k+i) by unfold D;omega)
  exact h.f.ok.2 _ p _ (prepared s _ (by omega)) w.1 w.2

theorem Foam.back (s : Bounds a c k m) (h : Foam a c k m j P)
    (d : Base a c k m) : Loss a c off (trim a P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  have g : Room a c (3*a) (trim a P) := by
    refine ⟨⟨⟨fun x p=>h.f.ok.1 _ p.1,?_⟩,fun x l u=>⟨h.f.gen _ l u,by omega⟩⟩,
      fun x l u=>⟨h.f.haveAt _ l u,by omega⟩⟩
    rintro y ⟨p,t⟩ z w d e
    exact ⟨h.f.ok.2 y p z w d e,by omega⟩
  have r (z) (l : z≤4*a) : trim a P z ↔ P z := and_iff_left l
  refine d.plain (j:=j) ⟨g,⟨h.q0,by omega⟩,fun g=>h.q1 g.1,fun _ p=>p.2⟩
    ⟨h.frame.lower,h.frame.upper,h.frame.odd,⟨h.frame.q2,by omega⟩,
      fun g=>h.frame.miss g.1,⟨h.frame.nextP,by omega⟩,?_,?_,
      fun z l u=>⟨h.frame.mid z l u,by omega⟩⟩ ?_
  · intro z l u o w;rw [r _ (by omega),r _ (by omega),h.frame.lo z l u o w]
  · intro z l u o;rw [r _ (by omega),r _ (by omega),h.frame.hi z l u o]
  obtain ⟨i,l,u,w⟩:=h.arc
  exact ⟨i,l,u,fun z b t=>⟨w z b t,by omega⟩⟩

theorem Foam.drop (s : Bounds a c k m) (h : Foam a c k m j P)
    (d : Base a c k m) (p : P x) (u : x≤4*a)
    (erase : ∀ z, P z → 4*a<z → D a c x z) :
    ¬Loss a c off (cut a c P x) := by
  have eq : cut a c P x = cut a c (trim a P) x := by
    funext z;apply propext
    exact ⟨fun w=>⟨⟨w.1,Nat.le_of_not_gt (fun l=>w.2 (erase z w.1 l))⟩,w.2⟩,
           fun w=>⟨w.1.1,w.2⟩⟩
  exact fun g=>(recursion.mp (h.back s d)).2 ⟨x,⟨p,u⟩,by rwa [←eq]⟩

theorem Foam.under (s : Bounds a c k m) (h : Foam a c k m j P)
    (d : Base a c k m) (x : Nat) (u : x≤3*a) (r : x≠3*a-1) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  by_cases b : x≤2*a+k+1
  · rintro ⟨p,g⟩
    exact h.drop s d p (by omega) (fun z q l=>by have :=h.cap z q;unfold D;omega) g
  by_cases g : x=3*a
  · subst x
    have f : Room a c (3*a+1) P := by
      refine ⟨h.f.toReady,?_⟩
      intro z l u
      by_cases d : z<3*a
      · exact h.f.haveAt z l d
      rw [show z=3*a by omega];exact h.q0
    exact (CoastPass.zero s.toSize s.e f (by omega)).reject
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k≤x)
  rw [Nat.add_assoc]
  exact Interior.low s h.f h.q0 h.q1 (h.frame.mid _ (by omega) (by omega)) (by omega) (by omega)

theorem Foam.live (s : Bounds a c k m) (h : Foam a c k m j P)
    (p : P x) (u : 4*a<x) : ∃ i, j<i ∧ i<m ∧ P (4*a+k+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  have :=h.cap _ p
  by_cases b : x<4*a+k+m
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤x)
    exact ⟨i,by omega,by omega,p⟩
  obtain ⟨y,l,r,w,t⟩:=popOther (by omega) (by omega) p h.ev
  have :=h.cap _ w
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤y)
  exact ⟨i,by omega,by omega,w⟩

#print axioms Foam.under
#print axioms Foam.live
end
end Screen.DuoPass.Y.Jump
