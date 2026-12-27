import CoastPassFlipPlay
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Tide
open Narrow

structure Trail (a c k n i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  idx : 4≤i ∧ i+2≤n ∧ i%2=0 ∧ (j=n-1 ∨ j=n)
  q : ∀ z, z≤a → (P (3*a+z) ↔ z≠i)
  top : ∀ z, 4*a≤z → z<5*a+2 →
    (P z ↔ z<4*a+i ∨ (4*a+k+i<z ∧ z<5*a ∧ z≠4*a+k+j))
  cap : ∀ z,P z → z<5*a+i
  be : pop P (5*a+2) (5*a+i)%2=0
variable (s:Bounds a c k n) (p:Trail a c k n i j P)
include s p

theorem Trail.bound (z) (h:P z) :
    z<4*a+i ∨ (4*a+k+i<z ∧ z<5*a ∧ z≠4*a+k+j) ∨ (5*a+2≤z ∧ z<5*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.cap _ h
  by_cases b:4*a≤z ∧ z<5*a+2
  · rw [p.top _ b.1 b.2] at h;omega
  omega

theorem Trail.debt : pop (CrestPass.hole a P) 1 (a+1)=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  apply popSingle (x:=i) (by omega) (by omega)
  · unfold CrestPass.hole;rw [p.q _ (by omega)];omega
  intro z l u h;unfold CrestPass.hole at h;rw [p.q z (by omega)] at h;omega

theorem Trail.cross (l:1≤x) (u:x<i) (w:n+x≤t) (v:t≤k+i+1) :
    Answer a c P (3*a+t) (4*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let R:=duo a c P (3*a+t) (4*a+x)
  have z:=(p.q t (by omega)).mpr (by omega)
  have g (r) (h:r≤a) : R (3*a+r) ↔ r≠i ∧ r≠t := by
    unfold R duo cut D;rw [p.q _ h];omega
  refine ⟨z,⟨(p.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    xMatch (P:=R) s (CrestPass.kept s.toSize p.f (by omega) (by omega))
      ((g 0 (by omega)).mpr (by omega)) ((g 1 (by omega)).mpr (by omega))
      (by rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,g _ (by omega),g _ (by omega)];omega)
      ?_ ?_ (oddPlus (by omega) (by omega) z (by omega) (by rw [Trail.debt s p]) c) ?_⟩
  · intro r h;have :=Trail.bound s p r h.1.1;have a:=h.1.2;have b:=h.2;unfold D at a b;omega
  · rw [holeCount _ (by omega : 4*a+1≤4*a+i) (by omega) (by omega : 4*a+1≤4*a+x)
      (by intro z l u;unfold R duo cut D;rw [p.top _ (by omega) (by omega)];omega)]
    split <;> omega
  exact maxTwo (i:=t) (j:=t) (by
    intro z l r h;unfold CrestPass.hole at h;rw [g z (by omega)] at h;omega)

theorem Trail.wing (l:4*a+k+i<x) (u:x<5*a) (px:P x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have y:pop P (4*a+k+i+1) (5*a)%2=1:=by
    rw [holeCount _ (by omega : 4*a+k+i+1≤5*a) (by omega) (by omega : 4*a+k+i+1≤4*a+k+j)
      (by intro z l u;rw [p.top _ (by omega) (by omega)];omega)]
    split <;> omega
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨px,by unfold D;omega⟩,GapPass.Wing.loss s (i:=i)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,?_,?_,?_⟩⟩
  · intro z v;unfold duo cut D;rw [p.q _ v];omega
  · intro z h;have :=Trail.bound s p z h.1.1;have :=h.1.2;unfold D at this;omega
  have d:=popDrop (P:=P) (Q:=duo a c P (3*a+1) x) (by omega : 4*a+k+i+1≤x)
    (by omega : x<5*a) px (by intro z l u;unfold duo cut D;exact
      ⟨fun r=>⟨r.1.1,by have :=r.2;omega⟩,fun r=>⟨⟨r.1,by omega⟩,by omega⟩⟩)
  rw [Gap.add _ (j:=5*a) (by omega) (by omega),
    pop0 (l:=5*a) (by intro z l u h;have :=Trail.bound s p z h.1.1;omega)]
  omega
#print axioms Trail.cross
#print axioms Trail.wing
end Tide
end
end Screen.Coast
