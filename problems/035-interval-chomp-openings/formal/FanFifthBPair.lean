import FanFifthBBand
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

variable {t g z : Nat}
structure Dock (a c k m t : Nat) (P : Board)  : Prop extends Band a c k m P where
  q0 : P (3*a)
  q1 : P (3*a+1)
  q5 : P (3*a+5)
  even : Narrow.even a P
  mid : ∀ j,m<j → j≤k → j≠t → P (3*a+j)

theorem Dock.few (s : Bounds a c k m) (b : Dock a c k m t P)
    (l : 3*a<x) (u : x≤4*a) (w : 3*a<y) (v : y≤3*a+m ∨ 3*a+k<y) :
    pop (CrestPass.hole a (duo a c P x y)) (m+1) (k+1)≤2 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply CrestPass.maxTwo (i:=t) (j:=x-3*a)
  intro z l u g
  apply Classical.byContradiction;intro h
  exact g ⟨⟨b.mid _ l (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Dock.settle (s : Bounds a c k m) (b : Dock a c k m t P)
    (l : 3*a+1<x) (u : x≤4*a) (p:P x)
    (r : 3*a+1<y) (w : y≤4*a) (q:P y) (d : x≠y) (v : y≤3*a+m ∨ 3*a+k<y)
    (same : duo a c P x y (4*a) ↔ duo a c P x y (3*a+k+m))
    (index : stop k m j) (h : j≤m)
    (cap : ∀ z,P z → 4*a<z → (¬Gone a c x y z ↔ z<4*a+j)) :
    Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨p,⟨q,by unfold D;omega⟩,Narrow.xMatch s (holdDuo s b.f (by omega) (by omega))
    ⟨⟨b.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨b.q1,by unfold D;omega⟩,by unfold D;omega⟩ same ?_ ?_
    (Narrow.two (by omega) u (by omega) w p q d b.even c) (b.few s (by omega) u (by omega) v)⟩
  · intro z e
    rw [duo_eq] at e
    by_cases z' : z≤4*a
    · exact .inl z'
    have :=(cap z e.1 (by omega)).mp e.2
    omega
  have hj : 1≤j := by unfold stop at index;omega
  rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),pop0 (l:=4*a+j) (by
    intro z l u e;rw [duo_eq] at e;have :=(cap z e.1 (by omega)).mp e.2;omega),
    popEq (Q:=P) (by
      intro z l u;rw [duo_eq]
      exact and_iff_left_of_imp fun p=>(cap z p (by omega)).mpr u)]
  exact b.slots _ index

end Ends
end
end Screen.DuoPass.FanFifth
