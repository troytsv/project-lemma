import ZeroPassPaired
import ZeroPassTiltBare
import ZeroPassTiltFloor
import CrestPassRail
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

structure Shape (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : ¬P (3*a+1)
  mid : ∀ i, m<i → i≤k → P (3*a+i)
  a0 : P (4*a)
  miss : ∀ i, m-1≤i → i≤m → ¬P (3*a+(k+i))
  cap : ∀ z,P z → 4*a<z → 4*a+k<z ∧ z<5*a-2

structure Main (a c k m : Nat) (P : Board) : Prop extends Shape a c k m P where
  even : hs a P%2=0
  odd : ys a k P%2=1
  head : ∃ i, Head a i P

structure FirstY (a k t : Nat) (P : Board) : Prop where
  mem : P (4*a+(k+t))
  lower : ∀ z, P z → 4*a<z → 4*a+(k+t)≤z
  pos : 1≤t

theorem Shape.first (_s : Bounds a c k m) (g : Shape a c k m P)
    (o : ys a k P%2=1) : ∃ t, FirstY a k t P := by
  unfold ys at o
  obtain ⟨x,l,u,p,d⟩:=popMin (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a+k≤x by omega)
  refine ⟨t,⟨by rwa [←Nat.add_assoc],?_,by omega⟩⟩
  intro z q e;exact Nat.le_of_not_gt fun b=>d _ (g.cap _ q e).1 (by omega) q

theorem FirstY.limit (s : Bounds a c k m) (g : Shape a c k m P) (z : FirstY a k t P) :
    t≤m-2 := by
  have :=s.sum;have :=s.offset;have :=s.l; have :=z.pos;have :=g.cap _ z.mem (by omega);omega

theorem FirstY.q (s : Bounds a c k m) (g : Shape a c k m P) (z : FirstY a k t P)
    (l : t≤i) (u : i≤m) : P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  exact ZeroRead.below s g.f z.mem (by unfold D;omega) (by omega)

theorem FirstY.h (s : Bounds a c k m) (g : Shape a c k m P) (z : FirstY a k t P)
    (l : 1≤i) (u : i≤t) : P (3*a+(k+i)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=z.limit s g
  exact ZeroRead.below s g.f z.mem (by unfold D;omega) (by omega)

theorem FirstY.minQ (s : Bounds a c k m) (g : Shape a c k m P) (z : FirstY a k t P) :
    ∃ i, 2≤i ∧ i≤t ∧ P (3*a+i) ∧ ∀ r, 1≤r → r<i → ¬P (3*a+r) := by
  have :=z.pos;have :=z.limit s g;have :=s.l
  have nz : pop (fun i=>P (3*a+i)) 1 (t+1) ≠ 0 := by
    rw [grow _ z.pos,bit1 (P:=fun i=>P (3*a+i)) (z.q s g (Nat.le_refl _) (by omega))];omega
  obtain ⟨i,l,u,r,v⟩:=popMin nz
  have : i≠1 := by rintro rfl;exact g.q1 r
  exact ⟨i,by omega,by omega,r,v⟩

theorem Shape.keep (s : Bounds a c k m) (g : Shape a c k m P)
    (l : 3*a<x) (d : x≠4*a) (u : x≤3*a+m ∨ 3*a+k<x) :
    Shape a c k m (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨⟨g.f.toReady.keep s.toSize (by omega),fun y v w=>⟨g.f.haveAt y v w,by unfold D;omega⟩⟩,
    ⟨g.q0,by unfold D;omega⟩,fun p=>g.q1 p.1,
    fun i v w=>⟨g.mid i v w,by unfold D;omega⟩,⟨g.a0,by unfold D;omega⟩,
    fun i v w p=>g.miss i v w p.1,fun z q=>g.cap z q.1⟩

#print axioms Shape.keep
end
end Screen.DuoPass.FifthHigh.Slant
