import DuoPassSeed
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

def nil : Board := fun _ => False
def atPt (z : Nat) : Board := fun y => y=z
def both (a : Nat) : Board := fun y => 6*a≤y ∧ y<6*a+2

def start (a c m i : Nat) (Q : Board) :=
  board a c i i 0 i (zs a m i Q) (cs a m i Q)

theorem bzero (s : Params a c r m) (v : slot m i) (Q : Board) :
    start a c m i Q (5*a) ∧
    cut a c (start a c m i Q) (5*a) =
      board a c i i 1 i (zs a m i Q) nil := by
  have := s.cm; have := s.length; have := s.away
  unfold slot at v
  refine ⟨.inr (.inl ⟨by omega,by omega⟩),?_⟩
  funext y; apply propext
  unfold start board cut D zs cs nil
  constructor
  · rintro ⟨p,d⟩
    rcases p with h|h|h|h
    · exact .inl h
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl h))
    omega
  rintro (p|p|p|p)
  · exact ⟨.inl p,by omega⟩
  · exact ⟨.inr (.inl (by omega)),by omega⟩
  · exact ⟨.inr (.inr (.inl p)),by omega⟩
  contradiction

theorem second (s : Params a c r m) (v : slot m i) (Q : Board) (u : x<a) (n : x≠i)
    {l : Nat} (e : l=min i x)
    (z : ∀ y, (zs a m i Q y ∧ (y<5*a+x ∨ 6*a+x-m≤y)) ↔ W y)
    (t : ∀ y, (cs a m i Q y ∧ 6*a+x-m≤y ∧ y<6*a+x) ↔ P y) :
    start a c m i Q (4*a+x) ∧
    cut a c (start a c m i Q) (4*a+x) = board a c i x 0 l W P := by
  have := s.cm; have := s.length; have := s.away
  unfold slot at v
  refine ⟨.inl ⟨by omega,?_,by omega,by omega⟩,?_⟩
  · exact fullAfter (complete s) (by omega) _
  funext y; apply propext
  unfold start board cut D
  rw [←z y,←t y]
  unfold zs cs
  constructor
  · rintro ⟨p,d⟩
    rcases p with h|h|h|h
    · exact .inl ⟨h.1,h.2.1,h.2.2.1,by omega⟩
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl ⟨h,by omega⟩))
    exact .inr (.inr (.inr ⟨h,by omega⟩))
  rintro (p|p|⟨p,h⟩|⟨p,h⟩)
  · exact ⟨.inl ⟨p.1,p.2.1,p.2.2.1,p.2.2.1⟩,by omega⟩
  · exact ⟨.inr (.inl (by omega)),by omega⟩
  · exact ⟨.inr (.inr (.inl p)),by omega⟩
  exact ⟨.inr (.inr (.inr p)),by omega⟩

theorem reject (h : Loss a c off P) (u : P x ∧ cut a c P x=Q)
    (g : Loss a c off Q) : False :=
  (recursion.mp h).2 ⟨x,u.1,by rwa [u.2]⟩

#print axioms bzero
#print axioms second

end
end Screen.DuoPass

