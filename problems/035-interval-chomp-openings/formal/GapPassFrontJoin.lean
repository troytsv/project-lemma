import GapPassFrontEnds
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

open CrestPass

open Narrow
namespace Solo


def RightTip (a c k n : Nat) : Prop :=
  ∀ {j : Nat} {P : Board}, Room a c (3*a) P → 3≤j → j≤n →
    (∀ t,t≤a → (P (3*a+t) ↔ t≠1 ∧ t≠j)) →
    (∀ y,P y → 4*a<y → 4*a+k+j<y ∧ y<5*a) →
    pop P (4*a+k+1) (5*a)%2=0 → Loss a c off P

theorem fromTip (h : RightTip a c k n) (s : Bounds a c k n) (f : Room a c (3*a) P)
    (l : 3≤i) (g : i<j) (u : j≤n) (o : i%2=1)
    (q : ∀ r, r≤a → (P (3*a+r) ↔ r≠j))
    (cap : ∀ z, P z → z≤4*a ∨ (4*a+i≤z ∧ z<4*a+j) ∨ (4*a+k+j<z ∧ z≤5*a))
    (low : P (4*a+i)) (tip : P (5*a))
    (left : pop P (4*a+2) (4*a+n+1)%2=1)
    (right : pop P (4*a+k+1) (5*a+1)%2=1) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have h : Cloud a c k n i j P := by
    refine ⟨⟨f,l,o,g,u,low,fun d=>(q _ (by omega)).mp d rfl,cap⟩,
      fun _ _ d=>(q _ (by omega)).mpr d,
      iff_of_true (by rw [show 4*a=3*a+a by omega];exact (q _ (by omega)).mpr (by omega))
        (by rw [Nat.add_assoc];exact (q _ (by omega)).mpr (by omega)),?_,left,right,?_⟩
    · have h : CrestPass.hole a P j:=fun d=>(q _ (by omega)).mp d rfl
      rw [popSingle (by omega) (by omega) h (by intro z l u p;exact Classical.byContradiction (fun d=>p
        ((q _ (by omega)).mpr d)))]
    rintro ⟨p,w⟩
    apply (recursion.mp w).2
    refine ⟨5*a,⟨tip,by unfold D;omega⟩,h
      (CrestPass.kept s.toSize f (by omega) (by omega)) (by omega) u ?_ ?_ ?_⟩
    · intro r l;unfold cut D;rw [q _ l];omega
    · intro y p d;have :=cap _ p.1.1;have :=p.1.2;have b:=p.2;unfold D at this b;omega
    rw [grow _ (by omega),bit1 tip] at right
    change pop _ (4*a+k+1) (5*a)%2=0
    rw [popEq (Q:=P)]
    · omega
    intro z l u;exact ⟨fun p=>p.1.1,fun p=>by
      have :=cap _ p;exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  exact h.loss s (h.ends s tip)

#print axioms fromTip
end Solo
end
end Screen.Coast.GapPass
