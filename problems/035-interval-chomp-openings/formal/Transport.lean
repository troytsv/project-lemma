import Candidates
namespace Rim
open Interval JournalSix
noncomputable section

def first (a c : Nat) := hole (a+2-2*c) (a+1-c)
def second (a c : Nat) := hole (a-c) (a-1)
def fan (a : Nat) (P : Board) :=
  P (a-1) ∧ (¬P 0 ∨ ((P 1 ↔ ¬P 2) ∧ ¬P a ∧ ¬P (a+1)))

/-- Three local obligations left below the final game. Each takes a closed board with
    the lower prefix and frozen strip present, with no bound on the upper game. -/
structure Stages (a c : Nat) : Prop where
  lower : Local a c off (Physical.Board a c) (8*a-c) (first a c) off
  middle : Local a c off (first a c) (4*a-3) (second a c) (fan a)
  upper : Local a c (fan a) (second a c) (3*a-c-2) (initial a c) (mark a c)

variable {a c x : Nat}

theorem transfer (s : Size a c) (h : Stages a c) (x : Nat) :
    opening a c x ↔ ∃ t, x+2*c+5=15*a+t ∧ goodAt a c (mark a c) (initial a c) t := by
  have := s.offset; have := s.width
  have r : Region a c := by unfold Region; omega
  have v : ¬fan a (second a c) := by
    unfold fan second hole
    omega
  have firstLaw := h.lower.hole (by omega) (fullAfter r (by omega)) (fun z => z)
  have nextLaw := h.middle.hole (by omega) (fun _ => .inr (by omega)) v
  have lastLaw := h.upper.hole (by omega) (fun _ => .inr (by omega)) (firstSafe s)
  rw [physicalOpen r,firstLaw]
  constructor
  · rintro ⟨i,u,w⟩
    obtain ⟨j,z,g⟩ := (nextLaw i).mp w
    obtain ⟨t,e,m⟩ := (lastLaw j).mp g
    exact ⟨t,by omega,m⟩
  rintro ⟨t,e,m⟩
  refine ⟨4*a-3+(3*a-c-2+t),by omega,(nextLaw _).mpr ⟨_,rfl,?_⟩⟩
  exact (lastLaw _).mpr ⟨t,rfl,m⟩

theorem sufficient (s : Size a c) (h : Stages a c) (f : forecast a c x) : opening a c x := by
  have := s.odd; have := s.even; have := s.offset
  apply (transfer s h x).mpr
  unfold forecast at f
  exact translated s (by omega) (by omega) (by omega)

theorem winning (s : Size a c) (h : Stages a c) :
    Wins a c .A (S a c) := by
  have := s.width; have := s.offset; have := s.even
  have w : winner a c := by unfold winner; omega
  obtain ⟨x,f⟩ := (nonempty (by omega) (by omega)).mpr w
  obtain ⟨p,n,k⟩ := sufficient s h f
  exact .choose x p n k

def boundary (a c : Nat) := ∀ t, exceptional a c t → ¬goodAt a c (mark a c) (initial a c) t

theorem complete (s : Size a c) (h : Stages a c) (b : boundary a c) (x : Nat) :
    opening a c x ↔ forecast a c x := by
  refine ⟨?_,sufficient s h⟩
  intro w
  obtain ⟨t,e,p⟩ := (transfer s h x).mp w
  rcases candidates s p with q|q
  · have := q.lt; have := q.rt; have := q.oddT
    have := s.odd; have := s.even; have := s.offset
    unfold forecast; omega
  exact False.elim (b t q p)

#print axioms transfer
#print axioms winning
#print axioms complete
end
end Rim
