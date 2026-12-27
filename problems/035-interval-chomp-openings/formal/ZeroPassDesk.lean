import ZeroPassLift
import CrestPassFifthCycle
import CoastPassXEven
import DuoPassYRise
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

def play2 (a c i j : Nat) (P : Board) := duo a c P (3*a+i) (3*a+j)

theorem left (_s : Bounds a c k m) (h : Desk a c 0 P) (t : i≤a) : P (3*a+i) := by
  by_cases d : i=a
  · rw [d,show 3*a+a=4*a+0 by omega]
    exact (h.small 0 (by omega)).mpr rfl
  exact h.f.haveAt _ (by omega) (by omega)

theorem smallTop (_s : Bounds a c k m) (h : Desk a c 0 P)
    (q : P y) (l : 4*a<y) : 4*a+3≤y ∧ y<5*a := by
  refine ⟨?_,h.stop _ q⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤y)
  exact Nat.le_of_not_gt fun v=>by have :=(h.small i (by omega)).mp q;omega

structure Vect (a c i j : Nat) (P Q : Board) : Prop where
  room : Room a c (3*a) Q
  q : ∀ z,z≤a → (Q (3*a+z) ↔ z≠i ∧ z≠j)
  top : ∀ z,4*a<z → (Q z ↔ P z ∧ ¬Gone a c (3*a+i) (3*a+j) z)
  even : pop (CrestPass.hole a Q) 1 (a+1)%2=0

theorem vect (s : Bounds a c k m) (h : Desk a c 0 P)
    (l : 1≤i) (u : i≤a) (v : 1≤j) (w : j≤a) (ne : i≠j) :
    Vect a c i j P (play2 a c i j P) := by
  have f : Room a c (3*a) P :=
    ⟨h.f.toReady,fun z l u=>h.f.haveAt z l (by omega)⟩
  refine ⟨holdDuo s f (by omega) (by omega),?_,fun z _=>duo_eq _ _ _ _ _ _,?_⟩
  · intro z b;unfold play2;rw [duo_eq,and_iff_right (left s h b)];unfold Gone D;omega
  exact Narrow.two (by omega) (by omega) (by omega) (by omega) (left s h u) (left s h w)
    (by omega) (by unfold Narrow.even;rw [pop0 (fun z _ v p=>p (left s h (by omega)))]) c

theorem deny (s : Bounds a c k m) (h : Desk a c 0 P)
    (l : 1≤i) (u : i≤a) (_v : 1≤j) (w : j≤a) (ne : i≠j)
    (g : Loss a c off (play2 a c i j P)) : ¬goodAt a c off P (3*a+i) :=
  fun p=>(Interval.recursion.mp p.2).2 ⟨3*a+j,⟨left s h w,by unfold D;omega⟩,g⟩

theorem Vect.zero (h : Vect a c i j P Q) (l : 1≤i) (v : 1≤j) : Q (3*a) :=
  (h.q 0 (by omega)).mpr (by omega)

theorem Vect.full (h : Vect a c i j P Q) (s : Bounds a c k m)
    (z : i≤m ∨ k<i) (w : j≤m ∨ k<j ∨ j=m+1) : Narrow.reserve a k m Q := by
  have :=s.w;have :=s.sum;have :=s.l
  intro t
  obtain ⟨b,l,u,d⟩ : ∃ b,m+1<b ∧ b≤k ∧ 3*a+b≠t :=
    ⟨if 3*a+k=t then k-1 else k,by split <;> omega⟩
  exact ⟨b,by omega,u,d,(h.q b (by omega)).mpr (by omega)⟩

end
end Screen.DuoPass.FifthHigh.ZeroRead
