import DuoPassLower
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}


def upon (a c : Nat) (F : Board) : Board := fun y => F y ∧ Physical.Board a c y

def closed (a c : Nat) (F : Board) : Prop :=
  (∀ y, y≤4*a → F y) ∧ (∀ y, F y → ∀ x, D a c x y → F x)

def typed (a c : Nat) (F : Board) (x j : Nat) : Prop :=
  2*a≤j ∧ F j ∧ ¬D a c x j

def clear (a c : Nat) (F : Board) (x j : Nat) : Prop :=
  ∀ y, F y → ¬D a c x y → ¬D a c j y → y<6*a

theorem closed.valid (t : closed a c P) : hold a c (upon a c P) :=
  ⟨fun _ h => h.2,fun _ l v => ⟨t.1 _ (by omega),v⟩,fun y w x d u => ⟨t.2 y w.1 x u,d⟩⟩

theorem typed.valid (s : Params a c r m) (t : typed a c P x j) :
    cut a c (upon a c P) x j := by
  refine ⟨⟨t.2.1,?_⟩,t.2.2⟩
  rw [show j=2*a+(j-2*a) by have := t.1; omega]
  exact fullAfter (complete s) (by omega) _

theorem clear.valid (t : clear a c P x j) :
    ∀ y, duo a c (upon a c P) x j y → y<6*a :=
  fun y h => t y h.1.1.1 h.1.2 h.2

def endShape (a m i : Nat) : Board := fun y =>
  (y<5*a+2 ∧ y≠4*a+2 ∧ y≠4*a+i) ∨ y=6*a+i-m ∨ (6*a≤y ∧ y<6*a+2)

def middle (a m j : Nat) : Board := fun y =>
  (y<5*a+2 ∧ y≠4*a+2 ∧ y≠4*a+(m-1) ∧ y≠4*a+j) ∨ y=6*a-1 ∨ y=6*a+1

def tip (a i : Nat) : Board := fun y =>
  (y≤5*a ∧ y≠4*a+i ∧ y≠4*a+1) ∨ y=6*a-1 ∨ y=6*a

theorem endClosed (s : Params a c r m) (h : 10≤m) (e : i=m-1 ∨ i=m-2) :
    closed a c (endShape a m i) := by
  have := s.length; have := s.away; have := s.cm
  unfold closed endShape D
  constructor <;> intros <;> omega

theorem midClosed (s : Params a c r m) (h : 10≤m) (u : 4≤j) (v : j≤m-2) :
    closed a c (middle a m j) := by
  have := s.length; have := s.away; have := s.cm
  unfold closed middle D
  constructor <;> intros <;> omega

theorem tipClosed (s : Params a c r m) (u : 4≤i) (v : i≤m-2) :
    closed a c (tip a i) := by
  have := s.length; have := s.away; have := s.cm
  unfold closed tip D
  constructor <;> intros <;> omega

theorem endBoard (s : Params a c r m) (h : 10≤m) (e : i=m-1 ∨ i=m-2) :
    board a c 2 i 0 2 (atPt (6*a+i-m)) (both a) = upon a c (endShape a m i) := by
  have := s.length; have := s.away
  funext y; apply propext; unfold board atPt both upon endShape
  by_cases p : Physical.Board a c y
  · simp [p]; constructor <;> intro <;> omega
  have k : y<2*a := Nat.lt_of_not_ge (fun t => p (by
    rw [show y=2*a+(y-2*a) by omega]; exact fullAfter (complete s) (by omega) _))
  simp [p]; omega

theorem tipBoard (s : Params a c r m) (u : 4≤i) (v : i≤m-2) :
    board a c i 1 0 1 (atPt (6*a-1)) (atPt (6*a)) = upon a c (tip a i) := by
  have := s.length; have := s.away
  funext y; apply propext; unfold board atPt upon tip
  by_cases p : Physical.Board a c y
  · simp [p]; constructor <;> intro <;> omega
  have k : y<2*a := Nat.lt_of_not_ge (fun t => p (by
    rw [show y=2*a+(y-2*a) by omega]; exact fullAfter (complete s) (by omega) _))
  simp [p]; omega

#print axioms endBoard
#print axioms tipBoard

end
end Screen.DuoPass

