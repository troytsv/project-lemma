import ZeroPassTideOpen
import CrestPassForkMoreLoss
import TiltLowEnd
namespace Screen.DuoPass.FifthHigh.Tide
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

structure Pool (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ i,i≤a → (P (3*a+i) ↔ i≠k+(m-2) ∧ i≠k+m)
  cap : ∀ z,P z → z<4*a+k+(m-2)
  two : ¬P (4*a+2)
  three : ¬P (4*a+k+3)
  sum : pop P (4*a+1) (5*a)%2=0
  left : ∀ j,4≤j → j≤m-4 → j%2=0 → pop P (4*a+1) (4*a+j)%2=0
  right : ∀ j,(j=2 ∨ (3≤j ∧ j%2=1)) → j≤m-3 → pop P (4*a+k+j+1) (5*a)%2=0

variable (s : Bounds a c k m) (p : Pool a c k m P)
include s p

theorem Pool.even : Narrow.even a P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  unfold Narrow.even
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
    pop0 (l:=1) (r:=2) (by intro z l u v;exact v ((p.q _ (by omega)).mpr (by omega))),
    CrestPass.countTwo (i:=k+(m-2)) (x:=k+m) (by omega) (by omega) (by omega) (by omega) (by omega)]
  intro z l u;rw [CrestPass.hole,p.q _ (by omega)];omega

theorem Pool.twin : P (4*a+1) ↔ P (4*a+3) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have h:=p.left 4 (by omega) (by omega) rfl
  rw [show 4*a+4=4*a+3+1 by omega,grow _ (by omega),show 4*a+3=4*a+2+1 by omega,
      grow _ (by omega),bit0 p.two,show 4*a+2=4*a+1+1 by omega,grow _ (by omega),
      pop0 (by intros;omega),show 4*a+1+1+1=4*a+3 by omega] at h
  by_cases q:P (4*a+1) <;> by_cases z:P (4*a+3) <;>
    first | exact iff_of_true q z | exact iff_of_false q z |
      (first | rw [bit1 q] at h | rw [bit0 q] at h)
  all_goals (first | rw [bit1 z] at h | rw [bit0 z] at h);omega

theorem Pool.again (g:P x) (u:4*a<x) :
    ∃ y,cut a c P x y ∧ Pool a c k m (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have w:=p.cap _ g
  obtain ⟨y,l,r,b,e,d⟩:=Fork.neighbor g (by omega : 4*a+1≤x) (by omega : x<5*a) p.sum
  have keep (v) (o : 4*a+1≤v) (h : v≤5*a) (f : pop P (4*a+1) v%2=0) :
      pop (duo a c P x y) (4*a+1) v%2=0 :=
    Fork.keepLeft g b e (by omega) l (by omega) (by omega) (d v o h f) f
  refine ⟨y,⟨b,by unfold D;omega⟩,kept s.toSize p.f (by omega) (by omega),?_,
     fun _ z=>p.cap _ z.1.1,fun z=>p.two z.1.1,fun z=>p.three z.1.1,
     keep _ (by omega) (by omega) p.sum,fun j a b f=>keep _ (by omega) (by omega) (p.left j a b f),?_⟩
  · intro j o;rw [duo_eq,p.q _ o];apply and_iff_left;unfold Gone D;omega
  intro j t h
  have f:=p.right j t h
  have a₀:=p.sum
  rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega)] at a₀
  exact Fork.keepRight g b e (by omega) r (by omega) (by omega)
    (d _ (by omega) (by omega) (by omega)) f

#print axioms Pool.again
#print axioms Pool.twin
end
end Screen.DuoPass.FifthHigh.Tide
