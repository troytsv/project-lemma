import GapPassBridgePlay
import CoastPassTidePlay
import CoastPassDock
namespace Screen.Coast.Wing.BPos
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000
open Narrow GapPass.Bridge

structure Path (a c k n i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  idx : 4≤i ∧ i+2≤n ∧ i%2=0 ∧ (j=n-1 ∨ j=n)
  q : ∀ z, z≤a → (P (3*a+z) ↔ z≠i)
  top : ∀ z, 4*a≤z → z<5*a+1 →
    (P z ↔ z<4*a+i ∨ (4*a+k+i<z ∧ z<5*a ∧ z≠4*a+k+j))
  cap : ∀ z,P z → z<5*a+i
  be : pop P (5*a+1) (5*a+i)%2=0

def trim (a:Nat) (P:Board) : Board:=fun z=>P z ∧ z<5*a

variable (s:Bounds a c k n) (p:Path a c k n i j P)
include s p

theorem Path.bound (z) (h:P z) :
    z<4*a+i ∨ (4*a+k+i<z ∧ z<5*a ∧ z≠4*a+k+j) ∨ (5*a+1≤z ∧ z<5*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.cap _ h
  by_cases b:4*a≤z ∧ z<5*a+1
  · rw [p.top _ b.1 b.2] at h;omega
  omega

theorem Path.trail : Tide.Trail a c k n i j (trim a P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨⟨⟨⟨fun z h=>p.f.ok.1 z h.1,?_⟩,fun z l r=>⟨p.f.gen _ l r,by omega⟩⟩,
    fun z l r=>⟨p.f.haveAt _ l r,by omega⟩⟩,p.idx,?_,?_,fun z h=>p.cap z h.1,?_⟩
  · intro y q z t u d;exact ⟨p.f.ok.2 y q.1 z t u d,Nat.lt_of_le_of_lt u q.2⟩
  · intro z l;unfold trim;rw [p.q _ l];omega
  · intro z l r;unfold trim
    by_cases h:z<5*a
    · rw [p.top _ l (by omega)];omega
    omega
  rw [pop0 (by intro z l r q;have :=q.2;omega)]

theorem Path.lift (h:Answer a c (trim a P) x y)
    (clear:∀ z, 5*a<z → z<5*a+i → D a c x z ∨ D a c y z) : Answer a c P x y:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨h.1.1,⟨h.2.1.1.1,h.2.1.2⟩,?_⟩
  have g:duo a c P x y=duo a c (trim a P) x y:=by
    funext z;apply propext
    refine ⟨fun q=>⟨⟨⟨q.1.1,?_⟩,q.1.2⟩,q.2⟩,fun q=>⟨⟨q.1.1.1,q.1.2⟩,q.2⟩⟩
    have :=p.bound s _ q.1.1
    by_cases e:z<5*a
    · exact e
    exact False.elim ((clear _ (by omega) (by omega)).elim q.1.2 q.2)
  rw [g];exact h.2.2

#print axioms Path.trail
#print axioms Path.lift
end
end Screen.Coast.Wing.BPos
