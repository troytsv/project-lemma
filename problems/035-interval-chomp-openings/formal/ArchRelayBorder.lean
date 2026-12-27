import ArchRelayTwigs
import ArchRelayLocal
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
/-- The exceptional two-move remainder when k=n and 4a+1 survives. -/
structure Edge (a c n : Nat) (P : Pos) : Prop extends Ready a c P where
  points : ∀ y, 2*a≤y → (P y ↔
    (y<3*a+2 ∧ y≠2*a+2 ∧ y≠2*a+n+1) ∨ y=4*a+1)

theorem border (s : Size a c n n) (h : Room a c b P) (v : 4*a≤b) (e : P (4*a+1)) :
    Edge a c n (duo a c P (2*a+(n+1)) (2*a+2)) := by
  have :=s.offset;have :=s.sum;have :=s.big
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),?_⟩
  intro y l
  unfold duo cut D
  constructor
  · intro u;omega
  intro u
  have p : P y := by
    rcases u with u|u
    · exact h.haveAt _ l (by omega)
    exact u.symm ▸ e
  exact ⟨⟨p,by omega⟩,by omega⟩

theorem Edge.after (h : Edge a c n P) (u : 2*a≤y) :
    duo a c P x t y ↔
    ((y<3*a+2 ∧ y≠2*a+2 ∧ y≠2*a+n+1) ∨ y=4*a+1) ∧ ¬D a c x y ∧ ¬D a c t y := by
  rw [duo,cut,cut,h.points _ u,and_assoc]

theorem Edge.no (h : Edge a c n P) (l : 2*a≤y)
    (x t : Nat) (u : ¬(((y<3*a+2 ∧ y≠2*a+2 ∧ y≠2*a+n+1) ∨ y=4*a+1) ∧
       ¬D a c x y ∧ ¬D a c t y)) :
    ink (duo a c P x t) y=false := by
  rw [offB,duo,cut,cut,h.points _ l,and_assoc];exact u

theorem Edge.yes (h : Edge a c n P) (l : 2*a≤y)
    (x t : Nat) (u : ((y<3*a+2 ∧ y≠2*a+2 ∧ y≠2*a+n+1) ∨ y=4*a+1) ∧
       ¬D a c x y ∧ ¬D a c t y) :
    ink (duo a c P x t) y=true := by
  rw [onB,duo,cut,cut,h.points _ l,and_assoc];exact u

theorem Edge.nMoves (s : Size a c n n) (h : Edge a c n P) :
    ∀ y, 2*a+n+2≤y → y<3*a → P y := by
  have :=s.offset;have :=s.sum;have :=s.big
  intro y l r; rw [h.points _ (by omega)];omega

theorem Edge.clear (s : Size a c n n) (h : Edge a c n P) : ¬Early a c P := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.odd
  have p : P (2*a) := (h.points _ (by omega)).mpr (by omega)
  have q : P (3*a+1) := (h.points _ (by omega)).mpr (by omega)
  have l : Low P (2*a) (2*a+(n+1)) false := by
    intro y i _ _ e
    have v : y=2*a := Nat.le_antisymm (Nat.le_of_not_gt fun g=>e _ (Nat.le_refl _) g p) i
    simp;omega
  rw [early s h.toReady l (top s s.odd (h.nMoves s _ (by omega) (by omega)))]
  rintro ⟨⟨i,b,u,z,_,v⟩,_⟩
  have v₀ : 3*a+max 1 0=3*a+1 :=rfl
  rw [v₀] at v
  change _%2=0 at v
  by_cases e : i=1
  · subst i;rw [popfull (h.nMoves s)] at z;omega
  rw [popSingle (Nat.le_refl _) (by omega : 3*a+1<3*a+i) q (by
    intro y l r p;have :=(h.points y (by omega)).mp p;omega)] at v
  omega
#print axioms border
#print axioms Edge.clear
end Relay
end
end Current.Wide.Arch

