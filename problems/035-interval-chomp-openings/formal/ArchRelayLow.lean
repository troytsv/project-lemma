import ArchCapeSteps
import ArchRelayTest
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem foundation (s : Size a c k n) (o : n%2=1) : Foundation a c k n := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  obtain ⟨r,l⟩:∃ r,n+(0+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,u⟩:∃ m,3+2*m+4=n := ⟨(n-7)/2,by omega⟩
  intro P h
  exact (lowerBoard s (CapeWord.certify l u) h.toReady
    (fun y t=>by have :=h.bound y t;omega)).mp (calculate.mpr (chain s h l u))

theorem elsewhere (s : Size a c k n) (o : n%2=1) (h : Room a c b P)
    (u : 4*a≤b) (l : 2*a≤x) (r : x<3*a) (e : ¬Eligible k n (x-2*a)) :
    ∃ y, a≤y ∧ y<4*a ∧ Answer a c P x y := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big;have :=s.odd
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l
  unfold Eligible at e
  by_cases z : j=0
  · subst j; exact ⟨a+2,by omega,by omega,left s o h (by omega)⟩
  by_cases w : j≤n
  · exact ⟨3*a,by omega,by omega,diagonal s o h u (by omega) w⟩
  by_cases v : j≤k+1
  · exact ⟨3*a,by omega,by omega,laterD s o h u (by omega) (by omega) (by omega)⟩
  by_cases t : j=k+n
  · rw [t,←Nat.add_assoc]
    exact ⟨3*a+n,by omega,by omega,finalN s o h u⟩
  exact ⟨a+1,by omega,by omega,middle s o h.toReady (h.haveAt _ (by omega) (by omega))
    (h.haveAt _ (by omega) (by omega)) (fun y b g=>h.haveAt y (by omega) (by omega))
    (by omega) (by omega)⟩

theorem lower (s : Size a c k n) (o : n%2=1) (h : Room a c b P)
    (u : 4*a+k+1≤b) (r : x<3*a) : ¬goodAt a c off P x := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  by_cases v : x<2*a
  · exact fun p=>h.clear s (by omega) ⟨x,v,p⟩
  by_cases z : Eligible k n (x-2*a)
  · obtain ⟨l,d,w⟩:=z
    obtain ⟨_,_,_,g⟩:=fullReturn s o (foundation s o) h u l d w
    rw [show 2*a+(x-2*a)=x by omega] at g
    exact g.reject
  obtain ⟨_,_,_,g⟩:=elsewhere s o h (by omega) (by omega) r z
  exact g.reject

theorem threshold (s : Size a c k n) (o : n%2=1) (g : n<k) (b : Nat) :
    (∀ P, Front a c (Physical.Board a c) b P → ∀ x, x<3*a → ¬goodAt a c off P x) ↔
      4*a+k+1≤b := by
  have :=s.offset;have :=s.sum;have :=s.big
  constructor
  · intro h
    exact Nat.le_of_not_gt fun e=>h _ (frontTrunc s (by omega : b≤4*a+k)) _
      (by omega : 2*a+(k+1)<3*a) (beforeTop s o (foundation s o) g)
  intro t P p x r
  exact lower s o (frontRoom s.region (by omega) p) t r
#print axioms foundation
#print axioms threshold
end Relay
end
end Current.Wide.Arch

