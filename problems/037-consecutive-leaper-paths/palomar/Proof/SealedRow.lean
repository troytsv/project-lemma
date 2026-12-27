module

public import Proof.EdgesHere

@[expose] public section

namespace Thin.Loss
open Fold
variable {r a k i j : Int} {p q : Dot}

namespace Board
variable (B : Board r 1 a)

theorem rail (ex : k=0 ∨ k=r) (l : 1≤i) (u : i<r) :
    B.chosen (k,i) (level r k,i) ∧ B.chosen (k,i) (level r k,i+1) := by
  have := B.hr
  have b : inked r 1 (k,i) := by simp only [inked];omega
  apply B.takes (B.dark b)
  intro x e
  have w := B.travel e b
  simp only [Prod.ext_iff,level] at w ⊢
  omega

theorem stalled (ex : k=0 ∨ k=r) (l : 1≤j) (u : j≤r)
    (L : j=1 → k%2=a) (R : j=r → (k+r)%2≠a)
    (w : B.chosen p (level r k,j)) : p.1=k := by
  have := B.hr
  have prev : B.chosen (k,j-1) (level r k,j) := by
    by_cases e : j=1
    · subst j
      exact B.pinL ex (L rfl)
    have t := (B.rail ex (i:=j-1) (by omega) (by omega)).2
    rwa [show j-1+1=j by omega] at t
  have here : B.chosen (k,j) (level r k,j) := by
    by_cases e : j=r
    · subst j
      simpa using B.pinR ex (by rw [show r+1-1=r by omega];exact R rfl)
    exact (B.rail ex l (by omega)).1
  rcases B.forced prev here (by simp only [ne_eq,Prod.mk.injEq];omega) w with rfl|rfl <;> rfl

theorem signal (p : Dot) (h : inked r 1 p) (s : Bool) :
    ∃ q, B.chosen p q ∧ B.aux q = B.mark p+signed s := by
  have b := B.dark h
  obtain ⟨q,v,z,e⟩ := B.step b s
  exact ⟨q,⟨b,v,z,by unfold signed at e;split at e <;> omega⟩,e⟩

end Board
end Thin.Loss
