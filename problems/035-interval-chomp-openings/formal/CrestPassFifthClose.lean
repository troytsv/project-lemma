import CrestPassFifthTrio
import CrestPassAFan
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Trio

theorem close (sz : Size a c k n) (e : n%2=0) (w : n+5≤k)
    (f : Room a c (3*a) P) (cap : ∀ y, P y → y<4*a)
    (l : 1≤x) (u : x<a) (d : x≠n+1) (j : i=2 ∨ i=3 ∧ x≠1) (t : x≠i)
    (q : ∀ y, y<a → (P (3*a+y) ↔ y≠i ∧ y≠n+1 ∧ y≠x)) : Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.big
  have p : pop (hole a P) 1 (k+n+1)=3 := by
    let Q : Pos := fun z=> z=i ∨ z=x
    have b := Incline.double (P:=Q) (l:=1) (r:=k+n+1) (by omega) (by omega)
      (by omega) (by omega) t.symm (by intro z _ _;rfl)
    have a' :=popDrop (Q:=Q) (P:=hole a P) (by omega : 1≤n+1)
      (by omega : n+1<k+n+1) (by rw [hole,q _ (by omega)];omega)
      (by intro z _ _; rw [hole,q z (by omega)];unfold Q;omega)
    omega
  have z : 1≤pop (hole a P) (n+1) (k+1) := by
    have :=monoPop (l:=n+1) (hole a P) (by omega : n+1+1≤k+1)
    rw [grow _ (by omega),bit1 (show hole a P (n+1) by rw [hole,q _ (by omega)];omega)] at this
    omega
  have h : ¬P (3*a+2) ∨ ¬P (3*a+3) ∧ P (3*a+1) := by
    rw [q _ (by omega),q _ (by omega),q _ (by omega)];omega
  have h1 : bit (hole a P) 1 + pop (hole a P) 2 (k+n) + bit (hole a P) (k+n) = 3 := by
    rw [grow _ (by omega),Rim.popAdd _ (j:=2) (by omega) (by omega),
      grow _ (by omega : 1≤1),pop0 (by intro y l u;omega)] at p
    omega
  refine readBoard sz e (by omega) f ((q 0 (by omega)).mpr (by omega))
    (fun _ g=>Nat.le_of_lt (cap _ g)) ?_ ?_
  · have h2 : 1≤pop (hole a P) 2 (n+1) := by
      have aux : hole a P i := by rw [hole,q _ (by omega)];omega
      have g:=monoPop (l:=2) (hole a P) (by omega : i+1≤n+1)
      rw [grow _ (by omega),bit1 aux] at g;omega
    rw [Rim.popAdd _ (j:=n+1) (by omega) (by omega),
      Rim.popAdd _ (l:=n+1) (j:=k+1) (by omega) (by omega)] at h1
    omega
  rintro m s rfl r g
  rw [offB.mpr (show ¬P (4*a) from fun z=>Nat.lt_irrefl _ (cap _ z)),header]
  refine trace m (fun j l u=>g _ l (by omega)) h (init r (g _ (by omega) (by omega))
    (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) ?_ z
    (plenty _ _ _ (by omega) (h.imp_right And.left)))
  rw [splitCount _ _ _ _ (by omega)] at h1
  unfold left gap
  simp only [gap,joint,Nat.add_assoc,spaceInk] at h1 ⊢
  omega

#print axioms close
end Trio
end
end Current.Wide.Arch.CrestPass
