import ArchRelayWindow
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem removeHigh (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (h : Room a c b P) (u : 4*a≤b) (l : n<j) (r : j≤k+1) (w : j%2=0)
    (e : pop P (4*a+(j-n)) (4*a+j)%2=1) :
    ∃ y, 4*a+1≤y ∧ y≤4*a+k ∧ Answer a c P (2*a+j) y := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  obtain ⟨y,d,v,p,g⟩:=removeOne s (window s o h u l r w)
    (by rw [span_eq s l r,e])
  exact ⟨y,d,v,h.haveAt _ (by omega) (by omega),p,liftRoof s o f g⟩

theorem fullReturn (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (h : Room a c b P) (u : 4*a+k+1≤b) (l : n<j) (r : j≤k+1) (w : j%2=0) :
    ∃ y, 4*a+1≤y ∧ y≤4*a+k ∧ Answer a c P (2*a+j) y := by
  refine removeHigh s o f h (by omega) l r w ?_
  rw [popfull (fun y _ _=>h.haveAt y (by omega) (by omega))]
  omega

theorem localTest (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (h : Room a c b P) (u : 4*a≤b) (l : n<j) (r : j≤k+1) (w : j%2=0)
    (z : j≠n+1 ∨ ¬P (4*a+1)) :
    goodAt a c off P (2*a+j) ↔ pop P (4*a+(j-n)) (4*a+j)%2=0 := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  have q:=window s o h u l r w
  have t : ¬cut a c P (2*a+j) (4*a+1) := by
    intro p;rcases z with z|z
    · exact p.2 (by unfold D;omega)
    exact z p.1
  rw [goodAt,and_iff_right (h.haveAt _ (by omega) (by omega)),
    iffNoOne s o f q t,span_eq s l r]

def trunc (a c m : Nat) (x : Nat) := Physical.Board a c x ∧ x<m

theorem frontTrunc (_s : Size a c k n) (w : b≤m) :
    Front a c (Physical.Board a c) b (trunc a c m) := by
  refine ⟨fun _ p=>p.1,fun y u z=>⟨z,by omega⟩,?_⟩
  intro y p x z d
  have v:=p.2
  exact ⟨z,by unfold D at d;omega⟩

theorem beforeTop (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (g : n<k) :
    goodAt a c off (trunc a c (4*a+k)) (2*a+(k+1)) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big;have :=s.odd
  have h:=frontRoom s.region (by omega : 2*a≤4*a+k)
    (frontTrunc s (Nat.le_refl _))
  rw [localTest s o f h (by omega) (by omega) (Nat.le_refl _) (by omega) (.inl (by omega))]
  have t : ¬trunc a c (4*a+k) (4*a+k) := fun p=>Nat.lt_irrefl _ p.2
  rw [show 4*a+(k+1)=4*a+k+1 by omega,pop,ite_eq_left (by omega),bit0 t,
    popfull (fun y _ _=>h.haveAt y (by omega) (by omega))]
  omega
#print axioms localTest
#print axioms beforeTop
end Relay
end
end Current.Wide.Arch

