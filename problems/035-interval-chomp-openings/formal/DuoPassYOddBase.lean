import DuoPassYFork
import DuoPassYPairsCount
import CoastPassUniversal
import NorthYParity
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

def Field (a k : Nat) (P : Board) :=
  ∀ z, P z → z≤4*a+1 ∨ (4*a+k+3≤z ∧ z<5*a)

def block (a : Nat) (P : Board) := pop P (3*a+3) (4*a+1)

structure OpenOdd (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  q2 : ¬P (3*a+2)
  t : Field a k P
  x1 : P (4*a+1)
  paired : Pairs a k m P ∨ ∃ i, Fork a k m i P
  even : block a P%2=0
  odd : pop P (4*a+k+3) (5*a)%2=1

theorem strip (s : Bounds a c k m) (f : Room a c (3*a) P)
    (_l : 3≤i) (_u : i≤m) (p : P (4*a+k+i)) (z) (v : i≤z) (b : z≤k+i) :
    P (3*a+z) := by
  have := s.sum;have := s.offset
  have h : Physical.Board a c (3*a+z) := by
    rw [show 3*a+z=2*a+(a+z) by omega];exact fullAfter s.region (by omega) _
  exact f.ok.2 _ p _ h (by omega) ((Gap.physicalD s.region).mp (by unfold D;omega)).2

theorem OpenOdd.cover (s : Bounds a c k m) (g : OpenOdd a c k m P) : Covers a k m P := by
  have :=s.sum; have :=s.offset
  obtain ⟨x,l,u,p⟩:=popPoint (show pop P (4*a+k+3) (5*a)≠0 by have :=g.odd;omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a+k≤x by omega)
  exact ⟨i,by omega,by omega,strip s g.f (by omega) (by omega) p⟩

theorem OpenOdd.mid (s : Bounds a c k m) (g : OpenOdd a c k m P)
    (z) (l : m<z) (u : z≤k+3) : P (3*a+z) := by
  obtain ⟨_,a,b,d⟩:=g.cover s;exact d z (by omega) (by omega)

theorem unique (s : Bounds a c k m) (f : Room a c (3*a) P) (p : Fork a k m i P)
    (l : 4*a+k+3≤z) (u : z<5*a) (w : P z) : z=4*a+k+i := by
  have := s.sum; have := s.offset; have := s.w
  have := p.lower; have := p.upper
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a+k≤z by omega)
  have b := strip s f (i:=j) (by omega) (by omega) w
  by_cases d : i<j
  · exact False.elim (p.high (by rw [Nat.add_assoc]; exact b _ (by omega) (by omega)))
  by_cases d : j<i
  · exact False.elim (p.low (b _ (by omega) (by omega)))
  omega

theorem drop (s : Bounds a c k m) (l : 3≤j) (u : j≤a) (w : P (3*a+j)) :
    block a (cut a c P (3*a+j))+1=block a P := by
  have :=s.l;have :=s.sum; have :=s.offset
  exact popDrop (by omega) (by omega) w (by
    intro z q r;unfold cut;apply and_congr_right;intro;unfold D;omega)

theorem pairRemains (s : Bounds a c k m) (l : 3≤x) (u : x≤a) (l' : 3≤y) (u' : y≤a)
    (_t : 3≤z) (v : z≤a) :
    duo a c P (3*a+x) (3*a+y) (3*a+z) ↔ P (3*a+z) ∧ z≠x ∧ z≠y := by
  have :=s.l;have :=s.sum;have :=s.offset
  unfold duo cut D;constructor
  · intro b;exact ⟨b.1.1,by omega⟩
  intro b;exact ⟨⟨b.1,by omega⟩,by omega⟩
#print axioms OpenOdd.cover
#print axioms unique

end
end Screen.DuoPass.Y

