import StrandFrame

namespace Interval.Strand.Reply.Triad
variable {a c : Nat}
set_option maxHeartbeats 3900000

def pins (a _c x : Nat) := (x≤3) ∨ (a-1≤x ∧ x≤a+3) ∨ (2*a+1≤x ∧ x≤2*a+3)
def loose (a c x : Nat) :=
  (4≤x ∧ x<c) ∨ (a+4≤x ∧ x<a+c) ∨ (2*a+4≤x ∧ x<2*a+c)
def roots (a c x : Nat) :=
  band (4) (c) x ∨ band (a+4) (a+c) x ∨ band (2*a+4) (2*a+c) x

theorem border (s : Size a c) :
    Frame a c (pins a c) (loose a c) (roots a c) := by
  obtain ⟨_,_,_⟩ := s
  constructor
  · intro x q; unfold anchor at q;unfold pins;omega
  · intro x q; unfold loose at q;unfold pins;omega
  · intro x q
    rcases q with q|q|q <;> obtain ⟨t,h,z⟩ := closeBand q (by omega) <;>
      exact ⟨t,by unfold roots;grind,z⟩
  · intro t d
    unfold roots band at d
    unfold loose
    rcases d with d|d|d <;> omega
  · intro x q t h
    unfold roots band at h;unfold D
    rcases q with v|v|v <;> rcases h with h|h|h <;> omega
  · intro x q t h
    unfold roots band at h;unfold D
    rcases q with v|v|v <;> rcases h with h|h|h <;> omega
  intro z h t d
  unfold roots band at h d;unfold D
  rcases h with h|h|h <;> rcases d with d|d|d <;> omega

theorem rightOne (s : Size a c) : counter a c (c) (2*a+1) := by
  have := s.line;have := s.bound
  refine answer s (by omega) (by omega) (by unfold D; omega) (by unfold D; omega) ?_
  have rule (z : Nat) : pos 16 (site a c) 57983 z ↔
      z=0 ∨ z=1 ∨ z=2 ∨ z=a-1 ∨ z=a ∨ z=a+1 ∨ z=a+2 ∨ z=2*a+2 ∨ z=3 ∨ z=a+3 ∨ z=2*a+3 := by
    simp only [posNext,posEmpty,site];simp +decide;omega
  refine (border s).seal s 57983 (by decide) (cutBound ..) ?_ ?_
  · intro z;rw [rule];unfold duo cut field hole D loose;omega
  intro z;rw [rule];unfold pins;omega
#print axioms rightOne

theorem rightTwo (s : Size a c) : counter a c (c) (2*a+2) := by
  have := s.line;have := s.bound
  refine answer s (by omega) (by omega) (by unfold D; omega) (by unfold D; omega) ?_
  have rule (z : Nat) : pos 16 (site a c) 57727 z ↔
      z=0 ∨ z=1 ∨ z=2 ∨ z=a-1 ∨ z=a ∨ z=a+1 ∨ z=a+2 ∨ z=2*a+1 ∨ z=3 ∨ z=a+3 ∨ z=2*a+3 := by
    simp only [posNext,posEmpty,site];simp +decide;omega
  refine (border s).seal s 57727 (by decide) (cutBound ..) ?_ ?_
  · intro z;rw [rule];unfold duo cut field hole D loose;omega
  intro z;rw [rule];unfold pins;omega
#print axioms rightTwo
end Interval.Strand.Reply.Triad
