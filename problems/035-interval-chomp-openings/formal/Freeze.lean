import Silence

namespace Interval

def Frozen (a c : Nat) (P : Board) (b : Nat) (U : Board) : Mark := fun Q =>
  Front a c P b Q ∧ (∀ x, P x → ¬free b U x → Q x)

/-- A prefix test, plus the obligation for attacking the omitted strip above it.
    There is no assumption on any of the moves kept in the next game. -/
structure Local (a c : Nat) (J : Mark) (P : Board) (b : Nat) (U : Board) (K : Mark) : Prop where
  below : ∀ Q, Frozen a c P b U Q →
      (J Q ∨ (∃ x, x<b ∧ goodAt a c J Q x) ↔ K (slide b U Q))
  strip : ∀ Q, Frozen a c P b U Q → ∀ i, ¬U i → Q (b+i) →
    J (cut a c Q (b+i)) ∨ ∃ x, x<b ∧ goodAt a c J (cut a c Q (b+i)) x

variable {a c b : Nat} {U P Q : Board} {J K : Mark}

theorem Frozen.step (h : Frozen a c P b U Q) (n : ∀ i, a≤i → U i)
    {i : Nat} (u : U i) : Frozen a c P b U (cut a c Q (b+i)) := by
  refine ⟨Front.cutAt h.1 (by omega), fun x hx f => ⟨h.2 x hx f,?_⟩⟩
  have lt : x<b+a := by
    by_cases e : x<b+a
    · exact e
    exact False.elim (f ⟨x-b,n _ (by omega),by omega⟩)
  have ne : x≠b+i := fun e => f ⟨i,u,e⟩
  unfold D
  omega

theorem Local.gate (g : Local a c J P b U K) (n : ∀ i, a≤i → U i) :
    Gate a c J b U K (Frozen a c P b U) where
  step _ h _ u _ := h.step n u
  test Q h := by
    rw [← g.below _ h]
    constructor
    · rintro (t|⟨x,f,p,w⟩)
      · exact .inl t
      by_cases lo : x<b
      · exact .inr ⟨x,lo,p,w⟩
      have x0 : x=b+(x-b) := by omega
      have v : ¬U (x-b) := fun u => f ⟨_,u,x0⟩
      have u := g.strip _ h (x-b) v (x0 ▸ p)
      rw [← x0] at u
      have no := recursion.mp w
      rcases u with j|⟨i,_,d⟩
      · exact False.elim (no.1 j)
      exact False.elim (no.2 ⟨i,d⟩)
    · rintro (t|⟨x,l,v⟩)
      · exact .inl t
      refine .inr ⟨x,?_,v⟩
      rintro ⟨i,_,e⟩; omega

theorem Local.openings (g : Local a c J P b U K) (n : ∀ i, a≤i → U i)
    (p : ∀ i, U i → P (b+i)) (m : ¬K U) (x : Nat) :
    goodAt a c J P x ↔ ∃ i, x=b+i ∧ goodAt a c K U i :=
  (g.gate n).full ⟨whole ..,fun _ t _ => t⟩ m p x

def hole (d r : Nat) : Board := fun x => x<d ∨ r≤x

theorem Local.hole {d l : Nat} (g : Local a c J P b (Interval.hole d l) K)
    (n : l≤a) (p : ∀ i, P (b+i)) (m : ¬K (Interval.hole d l)) (x : Nat) :
    goodAt a c J P x ↔ ∃ i, x=b+i ∧ goodAt a c K (Interval.hole d l) i :=
  g.openings (fun _ h => .inr (Nat.le_trans n h)) (fun i _ => p i) m x

end Interval

