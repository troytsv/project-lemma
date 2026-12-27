import StrandFrame

namespace Interval.Strand.Reply.Left
variable {a c : Nat}
set_option maxHeartbeats 3900000

def pins (a c x : Nat) := (x<3) ∨ (a-1≤x ∧ x≤a+2) ∨ (x=c) ∨ (2*a≤x ∧ x≤2*a+1)
def loose (a c x : Nat) :=
  (3≤x ∧ x<c-1) ∨ (a+3≤x ∧ x<a+c-1)
def roots (a c x : Nat) :=
  band (3) (c-1) x ∨ band (a+3) (a+c-1) x

theorem border (s : Size a c) :
    Frame a c (pins a c) (loose a c) (roots a c) := by
  obtain ⟨_,_,_⟩ := s
  constructor
  · intro x q; unfold anchor at q;unfold pins;omega
  · intro x q; unfold loose at q;unfold pins;omega
  · intro x q
    rcases q with q|q <;> obtain ⟨t,h,z⟩ := closeBand q (by omega) <;>
      exact ⟨t,by unfold roots;grind,z⟩
  · intro t d
    unfold roots band at d
    unfold loose
    rcases d with d|d <;> omega
  · intro x q t h
    unfold roots band at h;unfold D
    rcases q with v|v|v|v <;> rcases h with h|h <;> omega
  · intro x q t h
    unfold roots band at h;unfold D
    rcases q with v|v|v|v <;> rcases h with h|h <;> omega
  intro z h t d
  unfold roots band at h d;unfold D
  rcases h with h|h <;> rcases d with d|d <;> omega

theorem endA (s : Size a c) : counter a c (c-1) (a-1) := by
  have := s.line;have := s.bound
  refine answer s (by omega) (by omega) (by unfold D; omega) (by unfold D; omega) ?_
  have rule (z : Nat) : pos 16 (site a c) 1143 z ↔
      z=0 ∨ z=1 ∨ z=2 ∨ z=a ∨ z=a+1 ∨ z=a+2 ∨ z=c := by
    simp only [posNext,posEmpty,site];simp +decide;omega
  refine (border s).seal s 1143 (by decide) (cutBound ..) ?_ ?_
  · intro z;rw [rule];unfold duo cut field hole D loose;omega
  intro z;rw [rule];unfold pins;omega
#print axioms endA

theorem second (s : Size a c) : counter a c (c-1) (a+2) := by
  have := s.line;have := s.bound
  refine answer s (by omega) (by omega) (by unfold D; omega) (by unfold D; omega) ?_
  have rule (z : Nat) : pos 16 (site a c) 1471 z ↔
      z=0 ∨ z=1 ∨ z=2 ∨ z=a-1 ∨ z=a ∨ z=a+1 ∨ z=2*a ∨ z=2*a+1 ∨ z=c := by
    simp only [posNext,posEmpty,site];simp +decide;omega
  refine (border s).seal s 1471 (by decide) (cutBound ..) ?_ ?_
  · intro z;rw [rule];unfold duo cut field hole D loose;omega
  intro z;rw [rule];unfold pins;omega
#print axioms second
end Interval.Strand.Reply.Left
