import NearLineMiddlePassOdd
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x : Nat} {P : Board}

/-- Coordinates of A.md. All counts use original, unshifted indices on the
    first projected board. -/
def U (a : Nat) (P : Board) (x : Nat) := pop P a (a+x)
def H (a c : Nat) (P : Board) (x : Nat) := pop P (a+k a c+x) (2*a)
def T (a : Nat) (P : Board) (x : Nat) := pop P (2*a) (2*a+x)
def MinB (a : Nat) (P : Board) (i : Nat) :=
  P (a+i) ∧ ∀ j, j<i → ¬P (a+j)

structure Frame (a c : Nat) (P : Board) : Prop where
  field : closed a c P
  base : allA a c P

def LowTest (a c : Nat) (P : Board) (x : Nat) :=
  U a P x%2=1 ∧ H a c P x%2=1 ∧
    ((T a P x=0 ∧ ∃ b, b<x ∧ MinB a P b ∧ b%2=1) ∨
     (P (2*a) ∧ T a P x%2=1 ∧ H a c P x=1 ∧ P (2*a-1)))

/-- Only necessary conditions are required for high moves. -/
structure HighTest (a c : Nat) (P : Board) (r : Nat) : Prop where
  middle : ∀ t, c-1≤t → t<d a c-1 → ¬P (a+t)
  lowOdd : U a P (c-1)%2=1
  shortOdd : U a P (c-2)%2=1
  farOdd : pop P (a+k a c) (a+k a c+r)%2=1
  minOdd : ∃ b, b<c-2 ∧ MinB a P b ∧ b%2=1 ∧
    (∀ v, v<r → P (a+k a c+v) → b≤v) ∧
    (b<r → P (a+k a c+b) → U a P (c-1)=1)
  test : ∀ t, t≤c-2 →
    U a P t %2=1 ∨ pop P (a+k a c+t) (a+k a c+r)%2=1

def LowLaw (a c : Nat) := ∀ P, Frame a c P → ∀ x, x<c-1 →
  (goodAt a c off P x ↔ LowTest a c P x)
def HighLaw (a c : Nat) := ∀ P, Frame a c P → ∀ r, r<c-1 →
  goodAt a c off P (k a c+r) → HighTest a c P r

/-- B support is below i or at offsets ≥i. No C. -/
structure TwoFans (a c i : Nat) (P : Board) : Prop where
  field : closed a c P
  lt : i<c-1
  span : ∀ z, P z → z<a+i ∨ (a+k a c+i≤z ∧ z<2*a)

def FanLaw (a c : Nat) := ∀ i P, TwoFans a c i P →
  (Loss a c off P ↔
    (ground a P%2=0 ∧ U a P i%2=0 ∧ H a c P i%2=0) ∨
    (U a P i%2=1 ∧ H a c P i%2=1 ∧
      ∃ b, b<i ∧ MinB a P b ∧ ground a P%2=b%2))

theorem Frame.keep (h : Frame a c P) (l : a≤x) : Frame a c (cut a c P x) :=
  ⟨h.field.cutAt (Nat.zero_le _),fun z u p=>survives (h.base z u p) (by omega) (by omega)⟩

theorem middleA (s : Size a c) (h : Frame a c P) (l : c-1≤x) (u : x<d a c) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset
  unfold d at u
  rintro ⟨p,v⟩
  have k := twoA (x:=x) (y:=0) s h.field h.base p (by omega) (h.base 0 (by omega)
    (.inl (by omega))) (by omega) (by omega) (b:=0) (by omega) (.inl (by omega))
    (by unfold D; intro z t j r;omega) (by
      unfold above; rw [pop0 (by intro z i j t;have := t.2;have := t.1.2;unfold D at *;omega)])
  exact (recursion.mp v).2 ⟨_,k⟩

end
end NearPass
