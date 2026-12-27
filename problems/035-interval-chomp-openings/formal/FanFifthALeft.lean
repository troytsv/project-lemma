import FanFifthAStage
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
variable (s : Bounds a c k m) (h : Slab a c k m j P)
include s h

open FifthHigh.Dawn
theorem Slab.two : ¬goodAt a c off P (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e;have :=h.l;have :=h.u
  obtain ⟨i,l,u,e⟩ : ∃ i, 4≤i ∧ i≤6 ∧ pop P (4*a+k+i+1) (5*a)%2=1 := by
    by_cases v:j=4
    · have :=h.countFrom s (i:=4) (by omega) (by omega)
      rw [ite_eq_right (by omega : ¬4<j)] at this
      exact ⟨4,by omega,by omega,by omega⟩
    by_cases w:j=5
    · have :=h.countFrom s (i:=6) (by omega) (by omega)
      rw [ite_eq_right (by omega : ¬6<j)] at this
      exact ⟨6,by omega,by omega,by omega⟩
    have :=h.countFrom s (i:=5) (by omega) (by omega)
    rw [ite_eq_left (by omega : 5<j)] at this
    exact ⟨5,by omega,by omega,by omega⟩
  have z:=Dawn.lane s h.toDesk (by omega : 2≤2) (by omega) (by omega : 2<i) (by omega)
  exact ((h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (lane2 s (evenTop s) (closeBoth s).1 z (by omega) (by omega)
      (by rw [laneTail s (by omega) (by omega) (by omega)];exact e))).flip (by unfold D;omega)).reject

theorem Slab.left (l : 1≤i) (u : i≤k) : ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have g:=evenTop s
  obtain ⟨t,v⟩:=closeBoth s
  have h' :=h.two s
  have h:=h.toDesk
  by_cases b : i=1
  · subst i
    have f : Room a c (3*a) (cut a c P (3*a+1)):=⟨h.f.toReady.keep s.toSize (by omega),
      fun x l u=>⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩⟩
    have q (j) (b : j<a) (d : j≠1) : cut a c P (3*a+1) (3*a+j) :=
      ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
    rintro ⟨_,z⟩
    exact (Interval.recursion.mp z).2 ⟨_,down s f ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
      (fun p=>p.2 (.inl rfl)) (iff_of_true (q _ (by omega) (by omega)) (q _ (by omega) (by omega)))
      (fun j l u=>q _ (by omega) (by omega)) (q _ (by omega) (by omega))
      (by intro x p l;have :=p.2;unfold D at this;by_cases r : x=4*a
          · subst x;have :=(h.small 0 (by omega)).mp p.1;omega
          omega)⟩
  by_cases b : i=2
  · subst i;exact h'
  by_cases b : i=3
  · subst i;exact ((third s h (i:=m+1) (by omega) (by omega)).flip (by unfold D;omega)).reject
  by_cases r : m<i
  · exact (third s h r u).reject
  by_cases f : pop P (4*a+k+i+1) (5*a)%2=0
  · have z:=Dawn.lane s h (by omega : 2≤3) (by omega) (by omega : 3<i) (by omega)
    exact (h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
      (lane3 s g t v z (by omega) (by omega)
        (by rw [laneTail s (by omega) (by omega) (by omega)];exact f))).reject
  have z:=Dawn.lane s h (by omega : 2≤2) (by omega) (by omega : 2<i) (by omega)
  exact (h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (lane2 s g t z (by omega) (by omega)
      (by rw [laneTail s (by omega) (by omega) (by omega)];omega))).reject
end Window
end Ends
end
end Screen.DuoPass.FanFifth
