import GapPassSingle
import GapPassRailPlay
import GapPassTowerPlay
import GapPassLag
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

structure Lag (a c k n i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  idx : 4≤i ∧ i+2≤n ∧ i%2=0
  q : ∀ t, t≤a → (P (3*a+t) ↔ t≠i)
  top : ∀ t, t<a → (P (4*a+t) ↔ t<i ∨ k+i<t)
  b : P (5*a)
  cap : ∀ z, P z → z<5*a+i
  be : pop P (5*a+1) (5*a+i)%2=0

variable (s : Bounds a c k n) (p : Lag a c k n i P)
include s p

omit s in
theorem Lag.upper (l:4*a≤z) (u:z<5*a) :
    P z ↔ z<4*a+i ∨ 4*a+k+i<z := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l
  rw [p.top _ (by omega)];omega

theorem Lag.bound (h : P z) : z<4*a+i ∨ (4*a+k+i<z ∧ z<5*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.cap _ h
  by_cases v:4*a≤z ∧ z<5*a
  · have :=(Lag.upper p v.1 v.2).mp h;omega
  omega

theorem Lag.debt : pop (CrestPass.hole a P) 1 (a+1)=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  exact popSingle (x:=i) (by omega) (by omega) (fun h=>(p.q _ (by omega)).mp h rfl)
    (by intro z l u h;unfold CrestPass.hole at h;rw [p.q _ (by omega)] at h;omega)

theorem Lag.wing (l:4*a+k+i<x) (u:x≤5*a) (px:P x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨px,by unfold D;omega⟩,Wing.loss s (i:=i)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.idx,?_,?_,?_⟩⟩
  · intro z v;unfold duo cut D;rw [p.q _ v];omega
  · intro z h;have :=Lag.bound s p h.1.1;unfold duo cut D at h;omega
  have d:=popDrop (P:=P) (Q:=duo a c P (3*a+1) x) (by omega : 4*a+k+i+1≤x)
    (by omega : x<5*a+1) px (by intro z l u;unfold duo cut D;constructor <;> intro p <;> exact ⟨by grind,by omega⟩)
  rw [popfull (P:=P) (l:=4*a+k+i+1) (r:=5*a+1) (by
    intro z j w
    by_cases e:z=5*a
    · exact e ▸ p.b
    exact (Lag.upper p (by omega) (by omega)).mpr (by omega))] at d
  omega

#print axioms Lag.wing
end
end Screen.Coast.GapPass
