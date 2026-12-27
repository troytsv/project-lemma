import ArchLensWalk
import ArchUpperLiftLoss
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
open Upper
def rear (a k : Nat) (P : Pos) := pop P (3*a+k+1) (4*a)
def front (a j : Nat) (P : Pos) := pop P (4*a) (4*a+j)
theorem Tray.evenPair (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1) (f : Foundation a c k n)
    (v : Portable a c k n) (h : Tray a c k n j P) (u : rear a k P%2=0)
    (b : front a j P%2=0) : Loss a c off P :=
  Lift.loss s o w f v ⟨h.toReady,h.lo,h.hi,h.even,h.bound,h.row,h.first,u,b⟩

theorem Tray.trim (s : Size a c k n) (h : Tray a c k n j P)
    (l : 3*a+k+1≤x) (p : P x) : Tray a c k n j (cut a c P x) ∧
    rear a k (cut a c P x)+(if x<4*a then 1 else 0)=rear a k P ∧
    front a j (cut a c P x)+(if 4*a≤x then 1 else 0)=front a j P := by
  have :=s.sum;have :=s.wide;have :=s.big;have :=s.offset;have :=h.hi
  have b:=h.bound _ p
  have z:3*a+k+j<x := by
    by_cases t:x<3*a+k+j+1
    · have :=(h.first x (by omega) t).mp p;omega
    omega
  have y (i) (u : i<4*a+j) : cut a c P x i ↔ P i ∧ i≠x := by
    unfold cut D;apply and_congr_right;intro;omega
  refine ⟨⟨h.toReady.keep s (by omega),h.lo,h.hi,h.even,fun _ q=>h.bound _ q.1,?_,?_⟩,?_⟩
  · intro i d e;rw [y i (by omega),and_iff_left (by omega),h.row _ d e]
  · intro i d e;rw [y i (by omega),and_iff_left (by omega),h.first _ d e]
  unfold rear front
  by_cases q:x<4*a
  · rw [ite_eq_left q,ite_eq_right (show ¬4*a≤x by omega),Nat.add_zero]
    exact ⟨popDrop l q p (fun _ _ e=>y _ (by omega)),
      popEq fun i d e=>(y i e).trans (and_iff_left (by omega))⟩
  rw [ite_eq_right q,ite_eq_left (show 4*a≤x by omega),Nat.add_zero]
  exact ⟨popEq fun i d e=>(y i (by omega)).trans (and_iff_left (by omega)),
    popDrop (by omega) b p (fun i _ e=>y i e)⟩

theorem Tray.mismatch (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (f : Foundation a c k n) (v : Portable a c k n) (h : Tray a c k n j P)
    (e : rear a k P%2≠front a j P%2) : Play a c off true P := by
  have :=s.sum;have :=s.offset;have :=s.big
  by_cases g : rear a k P%2=1
  · obtain ⟨x,l,r,p⟩:=popPoint (P:=P) (l:=3*a+k+1) (r:=4*a) (by unfold rear at g;omega)
    obtain ⟨t,b,u⟩:=h.trim s l p
    rw [ite_eq_left r] at b;rw [ite_eq_right (show ¬4*a≤x by omega)] at u
    exact .pick p (t.evenPair s o w f v (by omega) (by omega))
  obtain ⟨x,l,r,p⟩:=popPoint (P:=P) (l:=4*a) (r:=4*a+j) (by unfold front at e;omega)
  obtain ⟨t,b,u⟩:=h.trim s (by omega) p
  rw [ite_eq_right (show ¬x<4*a by omega)] at b;rw [ite_eq_left l] at u
  exact .pick p (t.evenPair s o w f v (by omega) (by omega))
#print axioms Tray.mismatch
end Lens
end
end Current.Wide.Arch

