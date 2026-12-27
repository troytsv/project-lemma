import EdgeFifthLineTwo
import DuoPassYPairsCount
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def rear (k m u i : Nat) := (3≤i ∧ i<u) ∨ (k+u<i ∧ i≤k+(m-2))

theorem Line.keep (s : Bounds a c k m) (p : Line a c k m u P) (v : rear k m u i) :
    Line a c k m u (cut a c P (3*a+i)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  unfold rear at v
  refine ⟨⟨p.f.toReady.keep s.toSize (by omega),fun z h r=>⟨p.f.haveAt _ h r,by unfold D;omega⟩⟩,
    p.low,p.high,⟨p.q0,by unfold D;omega⟩,fun h=>p.q1 h.1,⟨p.q2,by unfold D;omega⟩,
    ⟨p.top,by unfold D;omega⟩,fun z h r=>⟨p.center z h r,by unfold D;omega⟩,
    fun z h r d=>p.gap z h r d.1,fun z h=>p.stop _ h.1,⟨p.y,by unfold D;omega⟩⟩

theorem Line.shrink (s : Bounds a c k m) (p : Line a c k m u P)
    (v : rear k m u i) (g : P (3*a+i)) :
    mass a k (cut a c P (3*a+i)) (m-2)+1=mass a k P (m-2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  unfold rear at v
  apply massLoss s g (by omega)
  intro z l
  unfold cut D;apply and_congr_right;intro _;omega

theorem Lane.smallest (s : Bounds a c k m) (p : Lane a c k m u P)
    (v : rear k m u i) (g : P (3*a+i)) (t : u=2) :
    ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  let R:=cut a c P (3*a+i)
  let Q:=cut a c R (3*a+2)
  have q : Line a c k m u R:=p.toLine.keep s v
  have small :=p.toLine.shrink s v g
  have eq : mass a k Q (m-2)=mass a k R (m-2) := by
    apply massEq
    intro z l; exact ⟨fun h=>h.1,fun h=>⟨h,by unfold D;omega⟩⟩
  apply Answer.reject (y:=3*a+2)
  refine ⟨g,q.q2,q.two (Q:=Q) (j:=1) s (.inl rfl)
    (q.f.toReady.keep s.toSize (by omega)) ?_ ?_ ⟨q.top,by unfold D;omega⟩ ?_ ?_ ?_⟩
  · intro z h
    exact (q.stop z h.1).resolve_right fun d=>h.2 (by unfold D;omega)
  · intro z h;exact ⟨q.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
  · intro z h
    have ng : R (3*a+z) → z≠1 := by intro r e;subst z;exact q.q1 r
    exact ⟨fun w=>⟨w.1,by have :=w.2;unfold D at this;omega,ng w.1⟩,
      fun w=>⟨w.1,by have :=w.2.1;unfold D;omega⟩⟩
  · change mass a k R (m-2)+1=mass a k P (m-2) at small
    have :=p.odd;rw [eq,ite_eq_right (by omega : ¬1=m+1)];omega
  intro z l h _
  exact iff_of_true ⟨q.center _ (by omega) (by omega),by unfold D;omega⟩
    ⟨q.center _ (by omega) (by omega),by unfold D;omega⟩

theorem Lane.unpaired (s : Bounds a c k m) (p : Lane a c k m u P)
    (v : 3≤l) (o : l%2=1) (h : l≤u) (_d : u≤l+1) :
    (pop P (3*a+l) (3*a+u)+pop P (3*a+k+u+1) (3*a+k+(m-2)+1))%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high;have :=s.e
  have q : pop P (3*a+3) (3*a+l)%2=0 := by
    rw [show 3*a+l=3*a+3+2*((l-3)/2) by omega]
    apply Y.pairedCount
    intro j b
    rw [Nat.add_assoc (3*a),Nat.add_assoc (3*a) _ 1]
    exact p.twin _ (by omega) (by omega) (by omega)
  have odd :=p.odd
  unfold mass at odd
  rw [Rim.popAdd _ (j:=3*a+l) (by omega) (by omega),
      Rim.popAdd _ (j:=3*a+u) (by omega) (by omega : 3*a+u≤3*a+(m-2)+1),
      Rim.popAdd _ (j:=3*a+k+u+1) (by omega) (by omega : 3*a+k+u+1≤3*a+k+(m-2)+1),
      popfull (l:=3*a+u) (r:=3*a+(m-2)+1) (by
        intro z t w
        obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
        exact p.center _ (by omega) (by omega)),
      popfull (l:=3*a+k+3) (r:=3*a+k+u+1) (by
        intro z t w
        obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
        exact p.center _ (by omega) (by omega))] at odd
  omega
#print axioms Lane.smallest
#print axioms Lane.unpaired
end
end Screen.DuoPass.EdgeFifth.Solo
