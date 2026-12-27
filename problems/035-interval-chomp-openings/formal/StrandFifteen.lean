import StrandTiny
import StrandWeave

namespace Interval.Strand.Center
variable {a c i : Nat}

def site (a c : Nat) : Nat → Nat
| 0 => 0
| 1 => 1
| 2 => 2
| 3 => a-1
| 4 => a
| 5 => a+1
| 6 => a+2
| 7 => 2*a
| 8 => 2*a+1
| 9 => 2*a+2
| 10 => c
| 11 => c-1
| 12 => 2*a-1
| 13 => c-2
| _ => 2*a-2

theorem indices {i : Nat} (h : i<15) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
theorem first {i : Nat} (h : i<7) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega

set_option maxHeartbeats 6000000

theorem present (q : Size a c) :
    core a c = pos 15 (site a c) 32767 := by
  obtain ⟨_,_,_⟩ := q
  funext x; apply propext
  constructor
  · intro v
    unfold core anchor at v
    have e : x=0 ∨ x=1 ∨ x=2 ∨ x=a-1 ∨ x=a ∨ x=a+1 ∨ x=a+2 ∨ x=2*a ∨ x=2*a+1 ∨ x=2*a+2 ∨ x=c ∨ x=c-1 ∨ x=2*a-1 ∨ x=c-2 ∨ x=2*a-2 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,by decide,rfl⟩
    · exact ⟨1,by decide,by decide,rfl⟩
    · exact ⟨2,by decide,by decide,rfl⟩
    · exact ⟨3,by decide,by decide,rfl⟩
    · exact ⟨4,by decide,by decide,rfl⟩
    · exact ⟨5,by decide,by decide,rfl⟩
    · exact ⟨6,by decide,by decide,rfl⟩
    · exact ⟨7,by decide,by decide,rfl⟩
    · exact ⟨8,by decide,by decide,rfl⟩
    · exact ⟨9,by decide,by decide,rfl⟩
    · exact ⟨10,by decide,by decide,rfl⟩
    · exact ⟨11,by decide,by decide,rfl⟩
    · exact ⟨12,by decide,by decide,rfl⟩
    · exact ⟨13,by decide,by decide,rfl⟩
    · exact ⟨14,by decide,by decide,rfl⟩
  rintro ⟨j,h,_,rfl⟩
  rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [site,core,anchor] <;> omega

theorem flags (q : Size a c) (u : Nat) : mark a (pos 15 (site a c) u) ↔ alert u := by
  refine guard (by decide) rfl rfl rfl rfl rfl rfl rfl ?_ u
  obtain ⟨_,_,_⟩ := q
  intro i l j h
  by_cases d : i=j
  · exact fun _ => d
  rcases indices l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases first h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [site] <;> omega

theorem action (q : Size a c) :
    Picture a c 15 (mark a) (site a c) drops alert := by
  refine ⟨?_,flags q⟩
  obtain ⟨_,_,_⟩ := q
  intro i l j h
  by_cases d : i=j
  · subst j
    exact iff_of_true (.inl rfl) (by rcases indices l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  rcases indices l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [site, D] <;>
    first | exact iff_of_true (by omega) (by decide) | exact iff_of_false (by omega) (by decide)

theorem strategy (s : Entry a c i) : goodAt a c (mark a) (field a c) i := by
  have := s.right
  refine ⟨.inl (by omega),(shrinking s).mpr ?_⟩
  rw [present s.toSize]
  exact (action s.toSize).done cert (by decide)

#print axioms strategy
end Interval.Strand.Center
