import FinalShelfJoin
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


structure Source (a c k m j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  mid : ∀ i, m<i → i≤k → P (3*a+i)
  cap : ∀ x, P x → 4*a≤x → 4*a+k<x ∧ x<5*a
  h : pop (CrestPass.hole a P) 1 (a+1)%2=0
  hm : ¬P (3*a+(k+m))
  h1 : P (3*a+(k+(m-1)))
  hh : ∃ i, 1≤i ∧ i<m-1 ∧ ¬P (3*a+(k+i))
  first : Bright a j P
  bound : j≤m

def bottom (a c : Nat) (P : Board) : Board :=
  fun x => duo a c P (3*a-1) (4*a-2) x ∧ x<4*a

theorem Source.bottomEq (s : Bounds a c k m) (h : Source a c k m j P)
    (r : x<4*a) : bottom a c P x ↔ P x ∧ x≠3*a-1 ∧ x≠4*a-2 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold bottom;rw [and_iff_left r,duo_eq];apply and_congr_right;intro p
  have z : x≠3*a+(k+m) := by intro e;subst x;exact h.hm p
  unfold Gone D;omega

theorem Source.bottomLow (s : Bounds a c k m) (h : Source a c k m j P) :
    lo a (bottom a c P) m=lo a P m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply holeEq;intro z b d;rw [h.bottomEq s (by omega)];apply and_iff_left;omega

theorem Source.bottomHigh (s : Bounds a c k m) (h : Source a c k m j P) :
    hi a k P m+1=hi a k (bottom a c P) m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply holeGain (by omega) (by omega) h.h1
  intro z b d;rw [h.bottomEq s (by omega)];apply and_congr_right;intro;omega

theorem Source.total (s : Bounds a c k m) (h : Source a c k m j P) :
    (lo a P m+hi a k P m+1)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have gone : CrestPass.hole a P a := by
    intro p;have :=h.cap _ p (by omega);omega
  have none : pop (CrestPass.hole a P) (m+1) (k+1)=0 := by
    apply pop0;intro z l r p;exact p (h.mid z (by omega) (by omega))
  have d :=h.h
  rw [grow _ (by omega),bit1 gone,Rim.popAdd _ (j:=m+1) (by omega) (by omega),
      Rim.popAdd _ (l:=m+1) (j:=k+1) (by omega) (by omega),none,Nat.zero_add,
      show a=k+m+1 by omega] at d
  unfold lo hi
  rw [show a=k+m+1 by omega]
  exact d

theorem Source.base (s : Bounds a c k m) (h : Source a c k m j P) :
    Base a c k m j (bottom a c P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.bound
  have r : Ready a c (duo a c P (3*a-1) (4*a-2)) :=
    (h.f.toReady.keep s.toSize (by omega : 2*a≤3*a-1)).keep s.toSize (by omega)
  have f : Ready a c (bottom a c P) := by
    refine ⟨⟨fun z p => r.ok.1 z p.1,?_⟩,fun z b d => ⟨r.gen z b d,by omega⟩⟩
    intro y p x b v t;exact ⟨r.ok.2 _ p.1 x b v t,by have :=p.2;omega⟩
  refine ⟨⟨f,fun _ p => p.2,?_,?_,?_,?_⟩,?_,?_,h.bound,?_⟩
  · intro z l b;rw [h.bottomEq s (by omega),and_iff_right (h.f.haveAt _ l b)];omega
  · exact (h.bottomEq s (by omega)).mpr ⟨h.q0,by omega,by omega⟩
  · rw [Nat.add_assoc];exact fun p => h.hm p.1.1.1
  · rw [h.bottomEq s (by omega)];omega
  · intro i l b;exact (h.bottomEq s (by omega)).mpr ⟨h.mid _ l b,by omega,by omega⟩
  · exact ⟨h.first.low,h.first.even,(h.bottomEq s (by omega)).mpr ⟨h.first.mem,by omega,by omega⟩,
      fun z l b p => h.first.first _ l b p.1.1.1⟩
  rw [h.bottomLow s,←h.bottomHigh s,←Nat.add_assoc];exact h.total s

#print axioms Source.base

end UpperShelf
end
end Screen.DuoPass.FifthHigh
