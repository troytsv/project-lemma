import ArchGateFrame
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem stopAt (s : Size a c k n) (o : n%2=1) (u : 2*n≤k+1) (h : Room a c b P)
    (t : lo a k+a<b) (r : x≤4*a+k) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd
  have y:v a k P%2=0:=by
    unfold v
    rw [popfull (fun i l v=>h.haveAt i (by unfold lo at l;omega)
      (by unfold hi at v;unfold lo at t;omega))]
    unfold lo hi;omega
  have z:P (hi a):=h.haveAt _ (by unfold hi;omega) (by unfold hi;unfold lo at t;omega)
  have q:=h.haveAt (lo a k+a) (by unfold lo;omega) t
  intro g
  obtain ⟨_,_,d⟩:=(through s o u h (by unfold lo at t;omega) r).mp g
  rcases d with ⟨f,_⟩|⟨_,_,i,t,h⟩
  · exact f z
  have e:i=lo a k:=Nat.le_antisymm (Nat.le_of_not_gt fun w=>t.left _ (Nat.le_refl _) w q) t.low
  rw [e,y] at h;unfold lo at h;omega

def notch (a c k : Nat) (x : Nat) :=
  Physical.Board a c x ∧ (x<lo a k+a ∨ x=lo a k+a+1)

theorem edgeFront (s : Size a c k n) (e : b≤lo a k+a) :
    Front a c (Physical.Board a c) b (notch a c k) := by
  have :=s.sum;have :=s.offset;have :=s.big
  refine ⟨fun _ p=>p.1,fun y u z=>⟨z,.inl (by omega)⟩,?_⟩
  intro y p x z d
  have v:=p.2;unfold D at d;exact ⟨z,by omega⟩

theorem atNotch (s : Size a c k n) (o : n%2=1) (u : 2*n≤k+1) :
    goodAt a c off (notch a c k) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd
  let Q:=notch a c k
  have g:=frontRoom s.region (by unfold lo;omega : 2*a≤lo a k+a)
    (edgeFront s (Nat.le_refl _))
  have l:2*a≤lo a k:=by unfold lo;omega
  have d:lo a k+1<hi a:=by unfold lo hi;omega
  have v₁:v a k Q%2=0:=by
    unfold v
    rw [popfull (fun i d h=>g.haveAt i (by omega) (by unfold hi at h;unfold lo;omega))]
    unfold lo hi;omega
  have t:Q (lo a k+1+a):=by
    refine ⟨⟨by omega,?_⟩,.inr (by omega)⟩
    rw [←Physical.monoid s.region.2.1,Interval.member s.region];omega
  have f:First a k Q (lo a k+1):=by
    refine ⟨by omega,d,t,?_⟩
    intro j b l q;have :=q.2;omega
  have y:w a k Q=1:=by
    refine popSingle (by omega : lo a k+a≤lo a k+1+a) (by omega : lo a k+1+a<hi a+a) t ?_
    intro z e h q;have :=q.2;omega
  refine (through s o u g (by unfold lo;omega) (by omega)).mpr
    ⟨rfl,fun p=>?_,.inr ⟨g.haveAt _ (by omega) (by unfold hi lo;omega),?_,_,f,?_⟩⟩
  · have :=p.2;omega
  · exact show w a k Q%2=1 by omega
  change v a k Q%2≠(lo a k+1)%2
  rw [v₁];unfold lo;omega

theorem sharp (s : Size a c k n) (o : n%2=1) (u : 2*n≤k+1) (b : Nat) :
    (∀ P, Front a c (Physical.Board a c) b P → ∀ x, x≤4*a+k → ¬goodAt a c off P x) ↔
    5*a+k+2≤b := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun t=>h _ (edgeFront s (by unfold lo;omega)) _ (by omega) (atNotch s o u))
  intro t P e x v
  exact stopAt s o u (frontRoom s.region (by omega) e) (by unfold lo;omega) v
#print axioms atNotch
#print axioms sharp
end Gate
end
end Current.Wide.Arch

