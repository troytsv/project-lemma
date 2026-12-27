import FanFifthARead
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

namespace Window
structure Solo (a c k i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  l : i=4 ∨ i=5
  q : ∀ j, j<a → (P (3*a+j) ↔ j≠i)
  cap : ∀ z,P z → 4*a≤z → 4*a+k+i<z ∧ z<5*a
  even : pop P (4*a) (5*a)%2=0

theorem Solo.base (s : Bounds a c k m) (h:Solo a c k i P) : Narrow.even a P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.l
  unfold Narrow.even
  rw [grow _ (by omega),bit1 (show CrestPass.hole a P a from fun p=>by have :=h.cap _ p (by omega);omega),
     popSingle (x:=i) (by omega) (by omega) (fun p=>(h.q _ (by omega)).mp p rfl)
       (by intro j l u p;apply Classical.byContradiction;intro d;exact p ((h.q _ u).mpr d))]

theorem Solo.wall (s : Bounds a c k m) (h : Solo a c k i P)
    (l:2≤j) (u:j<a) (p:P (3*a+j)) (n:j≠m+1) :
    Answer a c P (3*a+j) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.l
  have y : P (3*a+(m+1)):=(h.q _ (by omega)).mpr (by omega)
  refine ⟨p,⟨y,by unfold D;omega⟩,Narrow.bare s (holdDuo s h.f (by omega) (by omega))
    ⟨⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_
    (.inl ⟨⟨(h.q 1 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
    (Narrow.two (by omega) (by omega) (by omega) (by omega) p y (by omega) (h.base s) c) ?_⟩
  · intro z e;apply Nat.le_of_not_gt;intro d
    have :=h.cap _ e.1.1 (by omega);have :=e.2;unfold D at this;omega
  apply CrestPass.maxTwo (i:=j) (j:=m+1)
  intro z l u e
  apply Classical.byContradiction;intro d
  exact e ⟨⟨(h.q z (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Solo.loss (s : Bounds a c k m) (h:Solo a c k i P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have :=h.l
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,w⟩
    by_cases l:x≤3*a
    · exact Narrow.allLow s h.f ((h.q 0 (by omega)).mpr (by omega))
        ((h.q 1 (by omega)).mpr (by omega)) ((h.q _ (by omega)).mpr (by omega)) _ l ⟨p,w⟩
    by_cases u:4*a≤x
    · have v:=h.cap _ p u
      obtain ⟨y,l,u,q,d⟩:=popOther (by omega) v.2 p h.even
      have :=h.cap _ q l
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) v.2
      refine (Interval.recursion.mp w).2 ⟨_,⟨q,by unfold D;omega⟩,ih _ (n ▸ dec) (P:=duo a c P x y)
        ⟨holdDuo s h.f (by omega) (by omega),h.l,?_,
          fun z p=>h.cap z p.1.1,?_⟩ rfl⟩
      · intro j l;rw [duo_eq,h.q _ l];exact and_iff_left (by unfold Gone D;omega)
      have :=dropTwo (a:=a) (c:=c) p q (by omega) (by omega : 4*a≤x) v.2 l u (by omega) (by omega)
      have :=h.even;omega
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases b:j=1
    · subst j
      have t : route k m i=m+1 ∧ i=4 ∨ route k m i=k+6 ∧ i=5 := by unfold route;split <;> omega
      refine (Interval.recursion.mp w).2 ⟨_,⟨(h.q (route k m i) (by omega)).mpr (by omega),by unfold D;omega⟩,
        ash (P:=duo a c P (3*a+1) (3*a+route k m i)) s h.l (holdDuo s h.f (by omega) (by omega)) ?_ ?_⟩
      · intro j u;rw [duo_eq,h.q _ u];unfold Gone D;omega
      intro z e;apply Nat.lt_of_not_ge;intro d
      have :=h.cap _ e.1.1 d;have :=e.2;unfold D at this;omega
    by_cases r:j=m+1
    · subst j;exact ((h.wall s (j:=2) (by omega) (by omega) ((h.q _ (by omega)).mpr (by omega))
        (by omega)).flip (by unfold D;omega)).reject ⟨p,w⟩
    exact (h.wall s (by omega) (by omega) p r).reject ⟨p,w⟩
#print axioms Solo.loss
end Window
end Ends
end
end Screen.DuoPass.FanFifth
