import Middle
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

def edge (r m : Nat) := r+4-m
def strip (r m : Nat) (P : Board) := pop P (edge r m) (r+2)
def band (r m : Nat) (P : Board) := ∀ j, edge r m≤j → j<r+2 → P j
def four (r : Nat) (P : Board) := ∀ j, r≤j → j<r+4 → P j

/-- An exit visible only through this part of row A. -/
structure Veil (a c r m : Nat) (J : Mark) : Prop extends Params a c r m where
  large : 6≤m
  same : ∀ {P Q : Board}, (∀ j, edge r m≤j → j<a → (P j ↔ Q j)) → (J P ↔ J Q)
  oddMark : ∀ {P : Board}, J P → strip r m P%2=1 →
    ¬((P r ∨ P (r+1)) ∧ P (r+2) ∧ P (r+3))
  evenMark : ∀ {P : Board}, J P → strip r m P%2=0 →
    ¬P r ∧ P (r+1) ∧ ¬P (r+2) ∧ P (r+3)

theorem Veil.coord (s : Veil a c r m J) :
    m<edge r m ∧ edge r m≤r ∧ r+4<a := by
  have := s.away; have := s.large; have := s.length
  unfold edge; omega

theorem beforeBot (x : Nat) (u : j<a) :
    cut a c P x j ↔ P j ∧ j≠x := by
  apply and_congr_right; intro _
  unfold D; omega

theorem Veil.fixed (s : Veil a c r m J) (p : x<edge r m ∨ a≤x) :
    J (cut a c P x) ↔ J P := by
  refine s.same fun j d k => ?_
  rw [beforeBot _ k]; exact and_iff_left (by omega)

theorem Veil.complete (s : Veil a c r m J) (p : band r m P) : ¬J P := by
  have := s.coord; have := s.em
  have t : strip r m P=r+2-edge r m := popfull p
  intro e
  exact (s.evenMark e (by unfold edge at *; omega)).1 (p r (by omega) (by omega))

theorem Veil.fresh (s : Veil a c r m J) (p : four r P) : ¬J P := by
  intro e
  by_cases n : strip r m P%2=0
  · exact (s.evenMark e n).1 (p r (by omega) (by omega))
  exact s.oddMark e (by omega) ⟨.inl (p r (by omega) (by omega)),
    p _ (by omega) (by omega),p _ (by omega) (by omega)⟩

theorem Veil.lower (s : Veil a c r m J) (g : edge r m≤x) (v : x<r+2)
    (p : P x) : strip r m (cut a c P x)+1=strip r m P := by
  have := s.coord
  exact popDrop g v p (fun _ _ k => beforeBot _ (by omega))

theorem Veil.upper (s : Veil a c r m J) (v : r+2≤x) :
    strip r m (cut a c P x)=strip r m P := by
  have := s.coord
  apply popEq
  intro j _ k
  rw [beforeBot _ (by omega)]
  exact and_iff_left (by omega)

theorem Veil.useName (s : Veil a c r m J) (p : four r P) :
    ∃ y, r≤y ∧ y<r+4 ∧ P y ∧ ¬J (cut a c P y) := by
  have := s.coord
  by_cases g : strip r m P%2=0
  · refine ⟨r+3,by omega,by omega,p _ (by omega) (by omega),?_⟩
    intro z
    exact (s.evenMark z (by rw [s.upper (by omega),g])).1
      ((beforeBot _ (by omega)).mpr ⟨p _ (by omega) (by omega),by omega⟩)
  have d := p r (by omega) (by omega)
  have := s.lower (by omega) (by omega) d
  refine ⟨r,by omega,by omega,d,?_⟩
  intro z
  exact (s.evenMark z (by omega)).2.2.1
    ((beforeBot _ (by omega)).mpr ⟨p _ (by omega) (by omega),by omega⟩)

end
end Layers
