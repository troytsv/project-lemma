import FanFifthOffsets
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
def tailOnly (a k m i : Nat) (P : Board) :=
  ∀ z, P z → z≤4*a ∨ 4*a+k+i+1≤z ∧ z<4*a+k+m

def evenSide (a c k m : Nat) :=
  ∀ i j P, (i=4 ∨ i=m-3) → 2≤j → j<i → Room a c (3*a) P →
    (∀ z, z<a → (P (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ (z<k+m-1 ∨ z=k+m-1 ∧ P (4*a)))) →
    tailOnly a k m i P → pop P (4*a+k+i+1) (4*a+k+m)%2=0 → Loss a c off P

def oddSide (a c k m : Nat) :=
  ∀ i P, (i=4 ∨ i=m-3) → Room a c (3*a) P → P (4*a) →
    (∀ z, z<a → (P (3*a+z) ↔ z≠1 ∧ z≠i ∧ z<k+m-1)) →
    tailOnly a k m i P → pop P (4*a+k+i+1) (4*a+k+m)%2=1 → Loss a c off P

structure Start (a c k m i : Nat) (P : Board) extends MidBase a c k m i (mark i) P where
  d : i=4 ∨ i=m-3
  right : pop P (4*a+k+i+1) (4*a+k+m)%2=0

theorem Start.shape (s : Bounds a c k m) (w : Start a c k m i P) (l:j<a) :
    P (3*a+j) ↔ j≠i ∧ (j<k+m-1 ∨ j=k+m-1 ∧ P (4*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=w.hi
  rw [w.q j l];unfold mark;by_cases v:P (4*a) <;> simp [v] <;> omega

theorem Start.early (s : Bounds a c k m) (w : Start a c k m i P) (g:evenSide a c k m)
    (l:2≤j) (u:j<i) : Answer a c P (3*a+j) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=w.hi;have :=w.lo
  let R:=duo a c P (3*a+j) (3*a+1)
  have top:R (4*a) ↔ P (4*a):=
    ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨(w.shape s (by omega)).mpr (by omega),
    ⟨(w.shape s (by omega)).mpr (by omega),by unfold D;omega⟩,
    g i j R w.d l u (kept s.toSize w.f (by omega) (by omega)) ?_ ?_ ?_⟩
  · intro z h;rw [top];unfold R duo cut D;rw [w.shape s h]
    by_cases b:P (4*a) <;> simp [b] <;> omega
  · intro z h;by_cases b:z≤4*a
    · exact .inl b
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    have :=w.b t h.1.1;have y:=h.2;unfold D at y;omega
  rw [popEq (Q:=P)];exact w.right
  intro z a b;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩

theorem Start.last (s : Bounds a c k m) (w : Start a c k m i P) (g:oddSide a c k m)
    (h:P (4*a+k+m-1)) (p:P (4*a)) :
    Answer a c P (3*a+(k+m-1)) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=w.hi;have :=w.lo
  have :=w.d
  let R:=duo a c P (3*a+(k+m-1)) (3*a+1)
  refine ⟨(w.shape s (by omega)).mpr ⟨by omega,.inr ⟨rfl,p⟩⟩,
    ⟨(w.shape s (by omega)).mpr (by omega),by unfold D;omega⟩,
    g i R w.d (kept s.toSize w.f (by omega) (by omega))
      ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_ ?_⟩
  · intro z h;unfold R duo cut D;rw [w.shape s h];simp only [p,and_true];omega
  · intro z h;by_cases b:z≤4*a
    · exact .inl b
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    have :=w.b t h.1.1;have y:=h.2;unfold D at y;omega
  have d:=popDrop (Q:=R) (l:=4*a+k+i+1) (r:=4*a+k+m) (by omega) (by omega) h (by
    intro z l u;exact ⟨fun v=>⟨v.1.1,by have d:=v.1.2;unfold D at d;omega⟩,
      fun v=>⟨⟨v.1,by unfold D;omega⟩,by unfold D;omega⟩⟩)
  have :=w.right;omega

#print axioms Start.last
#print axioms Start.early
end
end Screen.DuoPass.FanFifth
