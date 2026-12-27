import StrandReply
import StrandWeave

namespace Interval.Strand.Reply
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
| 13 => 3
| 14 => a+3
| _ => 2*a+3

theorem indices {i : Nat} (h : i<16) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
theorem first {i : Nat} (h : i<7) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega

set_option maxHeartbeats 6000000

theorem flags (q : Size a c) (u : Nat) : mark a (pos 16 (site a c) u) ↔ alert u := by
  refine guard (by decide) rfl rfl rfl rfl rfl rfl rfl ?_ u
  obtain ⟨_,_,_⟩ := q
  intro i l j h
  by_cases d : i=j
  · exact fun _ => d
  rcases indices l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases first h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [site] <;> omega

theorem action (q : Size a c) :
    Picture a c 16 (mark a) (site a c) drops alert := by
  refine ⟨?_,flags q⟩
  obtain ⟨_,_,_⟩ := q
  intro i l j h
  by_cases d : i=j
  · subst j
    exact iff_of_true (.inl rfl) (by rcases indices l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  rcases indices l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [site, D] <;>
    first | exact iff_of_true (by omega) (by decide) | exact iff_of_false (by omega) (by decide)

theorem solved (s : Size a c) (u : Nat) (e : u∈safe) :
    Loss a c (mark a) (pos 16 (site a c) u) :=
  (action s).done cert e

theorem posNext (n : Nat) (L : Nat → Nat) (u x : Nat) :
    pos (n+1) L u x ↔ (u.testBit n = true ∧ L n=x) ∨ pos n L u x := by
  constructor
  · rintro ⟨i,l,p,d⟩
    by_cases e : i=n
    · subst i; exact .inl ⟨p,d⟩
    exact .inr ⟨i,by omega,p,d⟩
  rintro (⟨p,d⟩|⟨i,l,p,d⟩)
  · exact ⟨n,by omega,p,d⟩
  exact ⟨i,by omega,p,d⟩
theorem posEmpty (L : Nat → Nat) (u x : Nat) : pos 0 L u x ↔ False := by
  simp [pos]

#print axioms solved
end Interval.Strand.Reply
