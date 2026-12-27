import StrandFrame

namespace Interval.Strand.Reply.Even
variable {a c i : Nat}
set_option maxHeartbeats 3900000

def pins (a c x : Nat) := (x≤3) ∨ (a-1≤x ∧ x≤a+3) ∨ (c-1≤x ∧ x≤c) ∨ (x=2*a-1)
def loose (a c i x : Nat) :=
  (4≤x ∧ x<i) ∨ (a+4≤x ∧ x<a+i) ∨ (i+1≤x ∧ x<c-1) ∨ (2*a-c+1+i≤x ∧ x<2*a-1)
def roots (a c i x : Nat) :=
  band (4) (i) x ∨ band (a+4) (a+i) x ∨ band (i+1) (c-1) x ∨ band (2*a-c+1+i) (2*a-1) x

theorem border (s : Size a c) (l : 4≤i) (r : i+2≤c) (p : i%2=0) :
    Frame a c (pins a c) (loose a c i) (roots a c i) := by
  obtain ⟨_,_,_⟩ := s
  constructor
  · intro x q; unfold anchor at q;unfold pins;omega
  · intro x q; unfold loose at q;unfold pins;omega
  · intro x q
    rcases q with q|q|q|q <;> obtain ⟨t,h,z⟩ := closeBand q (by omega) <;>
      exact ⟨t,by unfold roots;grind,z⟩
  · intro t d
    unfold roots band at d
    unfold loose
    rcases d with d|d|d|d <;> omega
  · intro x q t h
    unfold roots band at h;unfold D
    rcases q with v|v|v|v <;> rcases h with h|h|h|h <;> omega
  · intro x q t h
    unfold roots band at h;unfold D
    rcases q with v|v|v|v <;> rcases h with h|h|h|h <;> omega
  intro z h t d
  unfold roots band at h d;unfold D
  rcases h with h|h|h|h <;> rcases d with d|d|d|d <;> omega

theorem mid (s : Size a c) (l : 4≤i) (r : i+2≤c) (p : i%2=0) : counter a c (i) (a) := by
  have := s.line;have := s.bound
  refine answer s (by omega) (by omega) (by unfold D; omega) (by unfold D; omega) ?_
  have rule (z : Nat) : pos 16 (site a c) 31855 z ↔
      z=0 ∨ z=1 ∨ z=2 ∨ z=a-1 ∨ z=a+1 ∨ z=a+2 ∨ z=c ∨ z=c-1 ∨ z=2*a-1 ∨ z=3 ∨ z=a+3 := by
    simp only [posNext,posEmpty,site];simp +decide;omega
  refine (border s l r p).seal s 31855 (by decide) (cutBound ..) ?_ ?_
  · intro z;rw [rule];unfold duo cut field hole D loose;omega
  intro z;rw [rule];unfold pins;omega
#print axioms mid
end Interval.Strand.Reply.Even
