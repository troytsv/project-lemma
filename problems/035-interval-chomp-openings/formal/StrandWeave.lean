import StrandField

namespace Interval.Strand

variable {a c i x s t : Nat}
set_option maxHeartbeats 3500000

theorem closeBand {l r : Nat} (p : l≤x ∧ x<r) (e : l%2=r%2) :
    ∃ t, band l r t ∧ (x=t ∨ x=t+1) := by
  by_cases h : x%2=l%2
  · exact ⟨x,⟨p.1,p.2,h⟩,.inl rfl⟩
  exact ⟨x-1,by unfold band;omega,by omega⟩

theorem cover (q : Entry a c i) (h : after a c i x) :
    core a c x ∨ ∃ t, leads a c i t ∧ (x=t ∨ x=t+1) := by
  rw [shape q] at h
  obtain ⟨⟨_,_,_⟩,_,_,_⟩ := q
  by_cases v : core a c x
  · exact .inl v
  right
  unfold core anchor at v
  have l : (3≤x ∧ x<i) ∨ (a+3≤x ∧ x<a+i) ∨ (2*a+3≤x ∧ x<2*a+i) ∨
      (i+1≤x ∧ x<c-2) ∨ (2*a-c+1+i≤x ∧ x<2*a-2) := by omega
  rcases l with k|k|k|k|k <;> obtain ⟨t,d,r⟩ := closeBand k (by omega) <;>
    exact ⟨t,by unfold leads; grind,r⟩

theorem allPaired (q : Entry a c i) : intact (leads a c i) (after a c i) := by
  intro t d
  rw [shape q,shape q]
  obtain ⟨⟨_,_,_⟩,_,_,_⟩ := q
  unfold leads band at d
  rcases d with d|d|d|d|d <;> omega

theorem touch (q : Entry a c i) (v : core a c x) (d : leads a c i t) :
    D a c x t ↔ D a c x (t+1) := by
  obtain ⟨⟨_,_,_⟩,_,_,_⟩ := q
  unfold core anchor at v
  unfold leads band at d
  unfold D
  rcases d with d|d|d|d|d <;> rcases v with (v|v)|v|v <;> omega

theorem keep (q : Entry a c i) (v : core a c x) (d : leads a c i t) :
    ¬D a c t x ∧ ¬D a c (t+1) x := by
  obtain ⟨⟨_,_,_⟩,_,_,_⟩ := q
  unfold core anchor at v
  unfold leads band at d
  unfold D
  rcases d with d|d|d|d|d <;> rcases v with (v|v)|v|v <;> omega

theorem lands (q : Entry a c i) (e : leads a c i s) (d : leads a c i t) :
    (D a c s t ∨ D a c (s+1) t ↔ D a c s (t+1) ∨ D a c (s+1) (t+1)) := by
  obtain ⟨⟨_,_,_⟩,_,_,_⟩ := q
  unfold leads band at d e
  unfold D
  rcases d with d|d|d|d|d <;> rcases e with e|e|e|e|e <;> omega

theorem shrinking (q : Entry a c i) :
    Loss a c (mark a) (after a c i) ↔ Loss a c (mark a) (core a c) := by
  have w : Weave a c (mark a) (after a c i) (core a c) (leads a c i) :=
    ⟨by have := q.line;have := q.bound;omega,fun _ => cover q,allPaired q,
    fun Q _ => markOnly (fun _ p => .inl p) Q,fun _ v _ => touch q v,fun _ v _ => keep q v,
    fun _ v _ => lands q v⟩
  rw [w.erase (cutBound ..),fixed q]

#print axioms shrinking
end Interval.Strand
