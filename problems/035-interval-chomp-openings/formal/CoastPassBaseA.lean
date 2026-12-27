import CoastPassBasis
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000

/-- The intact part, both A holes, and all surviving higher offsets from 5a. -/
def back (a c x y : Nat) (T : Board) : Board := fun z =>
  (z<5*a ∧ Physical.Board a c z ∧ z≠4*a+x ∧ z≠4*a+y) ∨
  (5*a≤z ∧ T (z-5*a))

def kept (a k x t : Nat) := a+t≠x ∧ (t<x ∨ x+k<t) ∧ t<a+x

def high (a : Nat) (P : Board) (t : Nat) := P (5*a+t)

theorem frontA (s : Bounds a c k n) (h : earlier a c n P)
    (pos : 1≤i) (l : i≤a) (u : j≤a) (d : i≠j)
    (r : ∀ t, high a P t ∧ kept a k i t ∧ kept a k j t ↔ Q t)
    (z : Loss a c off (back a c i j Q)) :
    Answer a c P (4*a+i) (4*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have eq : duo a c P (4*a+i) (4*a+j)=back a c i j Q := by
    funext x;apply propext
    by_cases b : x<5*a
    · have g : P x ↔ Physical.Board a c x := ⟨h.1 _,h.2.1 _ (by unfold base;omega)⟩
      unfold duo cut D back
      simp only [g,show ¬5*a≤x by omega,false_and,or_false]
      constructor
      · rintro ⟨⟨p,_⟩,_⟩; exact ⟨b,p,by omega,by omega⟩
      rintro ⟨_,p,_,_⟩;exact ⟨⟨p,by omega⟩,by omega⟩
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 5*a≤x)
    unfold duo cut D back
    simp only [b,false_and,false_or,show 5*a≤5*a+t by omega,true_and,Nat.add_sub_cancel_left,←r]
    unfold kept high
    constructor
    · rintro ⟨⟨p,_⟩,_⟩;exact ⟨p,by omega⟩
    rintro ⟨p,_,_⟩;exact ⟨⟨p,by omega⟩,by omega⟩
  have v : ¬D a c (4*a+i) (4*a+j) := by
    unfold D;omega
  exact reply s h (by omega) (by omega) (by omega) (by omega) v (by rw [eq];exact z)

def band (n : Nat) (p q : Prop) (t : Nat) :=
  t<n-2 ∨ t=n-2 ∧ p ∨ t=n-1 ∧ q

theorem partialRow (s : Bounds a c k n) (h : earlier a c n P)
    (d : t<n) :
    high a P t ↔ band n (high a P (n-2)) (high a P (n-1)) t := by
  have :=s.l; unfold band
  constructor
  · intro p
    by_cases b:t<n-2
    · exact .inl b
    by_cases f:t=n-2
    · exact .inr (.inl ⟨f,f ▸ p⟩)
    have f : t=n-1 := by omega
    exact .inr (.inr ⟨f,f ▸ p⟩)
  rintro (u|⟨rfl,p⟩|⟨rfl,p⟩)
  · exact low (x:=5*a+t) s h (by omega) (by omega)
  · exact p
  exact p

#print axioms frontA
end
end Screen.Coast
