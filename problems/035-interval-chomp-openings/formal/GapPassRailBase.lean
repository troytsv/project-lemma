import GapPassRailRead
import CoastPassXEven
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Rail

structure Form (a c n i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  idx : 4≤i ∧ i<n ∧ i%2=0 ∧ (j=0 ∨ 3≤j) ∧ j<n ∧ i≠j
  q : ∀ z, z≤a → (P (3*a+z) ↔ z≠i ∧ z≠n ∧ (j=0 ∨ (z≠2 ∧ z≠j)))
  x : P (4*a+1)
  b : P (5*a)
  t : P (5*a+1)
  hi : ∀ z, P z → (z<4*a+i ∨ 5*a≤z ∧ z<5*a+i) ∧ (j=0 ∨ z≤4*a+1 ∨ 5*a≤z ∧ z≤5*a+1)
  xe : pop P (4*a+2) (4*a+n+1)%2=0
  be : pop P (5*a+2) (5*a+n+1)%2=0

variable (s : Bounds a c k n) (p : Form a c n i j P)
include s p

theorem Form.evenQ : Narrow.even a P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  unfold Narrow.even
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
    pop0 (r:=2) (by intro z l u d;exact d ((p.q _ (by omega)).mpr (by omega))),Nat.zero_add]
  by_cases h:j=0
  · rw [countTwo (i:=i) (x:=n) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by intro z l u;unfold CrestPass.hole;rw [p.q _ (by omega)];omega)]
  rw [Rim.popAdd _ (j:=3) (by omega) (by omega),
    popSingle (x:=2) (by omega) (by omega) (mt (p.q _ (by omega)).mp (by omega)) (by intros;omega)]
  have g:=popDrop (P:=CrestPass.hole a P) (Q:=fun z=>z=i ∨ z=n)
    (show 3≤j by omega) (show j<a+1 by omega) (mt (p.q _ (by omega)).mp (by omega))
    (by intro z l u;unfold CrestPass.hole;rw [p.q _ (by omega)];omega)
  rw [Rim.popAdd _ (j:=n) (by omega) (by omega),
    popSingle (x:=i) (by omega) (by omega) (.inl rfl) (by intros;omega),
    popSingle (x:=n) (by omega) (by omega) (.inr rfl) (by intros;omega)] at g
  omega

theorem Form.right (l : n<y) (u : y≤a) : Answer a c P (3*a+y) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+y) (3*a+1)
  have p₁:=(p.q 1 (by omega)).mpr (by omega)
  have p₂:=(p.q y u).mpr (by omega)
  refine ⟨p₂,⟨p₁,by unfold D;omega⟩,?_⟩
  have top (z) (t:T z) : z≤4*a := by
    have :=(p.hi _ t.1.1).1;have d:=t.1.2;have h:=t.2;unfold D at d h;omega
  have ft:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have q0:T (3*a):=⟨⟨(p.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have q (z) (w:z≤a) : T (3*a+z) ↔ z≠i ∧ z≠n ∧ (j=0 ∨ z≠2 ∧ z≠j) ∧ z≠y ∧ z≠1 := by
    unfold T duo cut D;rw [p.q _ w];omega
  by_cases g : y<k+n
  · obtain ⟨z,b,t,d⟩:∃ z,n<z ∧ z≤k ∧ z≠y:=
      ⟨if y=n+1 then n+2 else n+1,by split <;> omega⟩
    exact Narrow.bareAny (P:=T) s ft q0 top
      (.inr (by rw [show 4*a=3*a+a by omega,Nat.add_assoc,q _ (by omega),q _ (by omega)];omega))
      (Narrow.two (by omega) (by omega) (by omega) (by omega) p₂ p₁ (by omega) (Form.evenQ s p) c)
      ⟨z,b,t,(q _ (by omega)).mpr (by omega)⟩
  refine terminal (P:=T) (i:=i) (j:=j) s ft q0 (fun t=>t.2 (.inl rfl)) top
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro x l u;rw [q _ (by omega)];omega
  rw [show 4*a=3*a+a by omega,Nat.add_assoc,q _ (by omega),q _ (by omega)];omega

theorem Form.last : Answer a c P (4*a+1) (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨p.x,⟨p.b,by unfold D;omega⟩,Narrow.xEven s (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ⟨⟨(p.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨(p.q 1 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_ ?_ ?_⟩
  · intro z t;have :=(p.hi _ t.1.1).1;have d:=t.1.2;have h:=t.2;unfold D at d h;omega
  · rw [popEq (Q:=P) (by intro z l u;exact ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact p.xe
  · rw [popEq (Q:=CrestPass.hole a P) (by
      intro z l u;unfold CrestPass.hole;exact not_congr
        ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact Form.evenQ s p
  rw [pop0 (by intro z l u h;exact h ⟨⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
  omega
#print axioms Form.right
#print axioms Form.last
end Rail
end
end Screen.Coast.GapPass
