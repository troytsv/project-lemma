import GapPassHomeShort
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

structure Flat (a c k n:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  base:∀ z,z≤k → P (3*a+z)
  last:¬P (3*a+(k+n))
  cap:∀ z,P z → 4*a≤z → 4*a+2≤z ∧ z≤4*a+k+1
  h:hs a P%2=0
  e:pop P (4*a+2) (5*a)%2=0

theorem Flat.low (s:Bounds a c k n) (p:Flat a c k n P) (l:3*a+1<x) (u:x<4*a) (g:P x):
    Answer a c P x (3*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let T:=duo a c P x (3*a+1)
  have h:=p.base 1 (by omega)
  obtain ⟨j,b,v,d⟩:∃ j,n<j ∧ j≤k ∧ x≠3*a+j:=⟨if x=3*a+k then k-1 else k,by split <;> omega⟩
  refine ⟨g,⟨h,by unfold D;omega⟩,bareAny (P:=T) s (kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.base 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ (.inr ?_)
    (Narrow.two (by omega) (by omega) (by omega) (by omega) g h (by omega) p.h c)
    ⟨j,b,v,⟨⟨p.base _ v,by unfold D;omega⟩,by unfold D;omega⟩⟩⟩
  · intro z h;apply Nat.le_of_not_gt;intro r
    have :=p.cap _ h.1.1 (by omega);have :=h.2;unfold D at this;omega
  rw [Nat.add_assoc]
  exact iff_of_false (fun v=>by have :=p.cap _ v.1.1 (by omega);omega) (fun v=>p.last v.1.1)

theorem Flat.play (s:Bounds a c k n) (p:Flat a c k n P):Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction w:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,h,d⟩
    by_cases high:4*a≤x
    · have :=p.cap _ h high
      obtain ⟨y,l,r,g,b⟩:=popOther (by omega) (by omega) h p.e
      have dec:=size_down (Q:=duo a c P x y) (fun _ t=>t.1.1) h
        (fun t=>t.1.2 (.inl rfl)) (5*a) (by omega)
      obtain ⟨eq,_,e⟩:=Narrow.upperPair (by omega) (by omega) (by omega) r h g b.symm c
      refine (Interval.recursion.mp d).2 ⟨y,⟨g,by unfold D;omega⟩,
        ih _ (w ▸ dec) (P:=duo a c P x y)
        ⟨kept s.toSize p.f (by omega) (by omega),
          fun z u=>(eq _ (by omega)).mpr (p.base _ u),fun t=>p.last t.1.1,
          fun z v=>p.cap _ v.1.1,?_,?_⟩ rfl⟩
      · unfold duo;rw [FifthHigh.extra (by omega),FifthHigh.extra (by omega)];exact p.h
      have :=e (4*a+2) (5*a) (by omega) (by omega) l r (by omega);have :=p.e;omega
    by_cases low:x≤3*a
    · exact Narrow.allLow s p.f (p.base 0 (by omega)) (p.base 1 (by omega))
        (p.base _ (by omega)) x low ⟨h,d⟩
    by_cases one:x=3*a+1
    · subst x;exact ((p.low s (by omega) (by omega) (p.base 2 (by omega))).flip (by unfold D;omega)).reject ⟨h,d⟩
    exact (p.low s (by omega) (by omega) h).reject ⟨h,d⟩
#print axioms Flat.play
end Shade
end
end Screen.DuoPass.Film
