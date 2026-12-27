import NearLineMiddleHallRows
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Left (a c : Nat) (P : Board) (i : Nat) := i<k a c ∧ P (2*a+i)
def Right (a c : Nat) (P : Board) (i : Nat) := i<c-1 ∧ P (2*a+k a c+i)

structure First (a c : Nat) (P : Board) (b : Nat) : Prop where
  mem : Left a c P b
  least : ∀ i, Left a c P i → b≤i

def V (a c : Nat) (P : Board) (t : Nat) := pop P (2*a+k a c+t) (3*a)
def Avoid (a c : Nat) (P : Board) (d : Nat) :=
  ∀ t, 0<t → t≤k a c → T a P t%2=d → V a c P t%2≠d
def Twin (a c : Nat) (P : Board) (b : Nat) :=
  L a c P=1 ∧ F a c P=1 ∧ Right a c P b

structure Zero (a c : Nat) (P : Board) : Prop where
  evenB : above a P%2=0
  evenC : T a P a%2=0
  guard : ∀ b, First a c P b → b%2=0 → Avoid a c P 1 ∧ ¬Twin a c P b

def One (a c : Nat) (P : Board) :=
  above a P%2=1 ∧ L a c P%2=1 ∧ F a c P%2=1 ∧ Avoid a c P 0 ∧
  ∃ b, First a c P b ∧ b%2=0 ∧ ∀ f, Right a c P f → b<f ∨ (b=f ∧ L a c P=1)

def Valid (a c : Nat) (P : Board) := Zero a c P ∨ One a c P

theorem First.unique (u : First a c P b) (v : First a c P i) : b=i :=
  Nat.le_antisymm (u.least _ v.mem) (v.least _ u.mem)

theorem oddMin (b0 : above a P%2=0) (e : T a P a%2=0)
    (f : First a c P b) (o : b%2=1) : Valid a c P :=
  .inl ⟨b0,e,fun _ g h => by have := f.unique g;omega⟩

theorem bothEven (s : Size a c) (b0 : above a P%2=0) (e : L a c P%2=0)
    (g : F a c P%2=0) (p : Avoid a c P 1) : Valid a c P :=
  .inl ⟨b0,by rw [counts s];omega,fun _ _ _ => ⟨p,fun h=>by have := h.1;omega⟩⟩

end
end NearPass.Two
namespace NearPass
open Interval NearRim Hall

def TwoRowsLaw (a c : Nat) := ∀ {P}, Rows a c P → (Loss a c off P ↔ Two.Valid a c P)

end NearPass
