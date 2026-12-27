module

public import Proof.NoConflict

@[expose] public section
namespace Thin.Fold.Design

variable {r m a k i : Int} (D : Design r m a) {s : State}

theorem outerLeft (h : D.slot k 0) (t : Use D.left.all (k,0)) : D.onAt s k 1 := by
  have b := (D.border h.1 h.2.1).mp h
  rcases D.left.reserved t b with ⟨rfl,u⟩|⟨rfl,v⟩|z
  · have := D.sizes
    have := D.T.edges
    have := D.topL
    exact .inl (.inl ⟨rfl,by unfold Cap.cross;omega⟩)
  · have := D.sizes
    have := D.B.edges
    have := D.botL
    exact .inl (.inr (.inl ⟨rfl,by unfold Cap.cross;omega⟩))
  exact .inl (.inr (.inr (.inl ⟨rfl,z⟩)))

theorem outerRight (h : D.slot k (m-1)) (t : Use D.right.all (k,m)) : D.onAt s k (m-1) := by
  have b := (D.farBorder h.1 h.2.1).mp h
  rcases D.right.reserved t b with ⟨rfl,u⟩|⟨rfl,v⟩|z
  · have := D.sizes
    have := D.T.edges
    have := D.topR
    exact .inl (.inl ⟨rfl,by unfold Cap.cross;omega⟩)
  · have := D.sizes
    have := D.B.edges
    have := D.botR
    exact .inl (.inr (.inl ⟨rfl,by unfold Cap.cross;omega⟩))
  exact .inl (.inr (.inr (.inr ⟨rfl,z⟩)))

theorem noWings (s : State) : Apart (D.vertical s) D.outer := by
  intro q h g
  obtain ⟨⟨k,i⟩,u,rfl⟩ := Batch.uses.mp h
  change D.slot k i at u
  change Use D.outer (k,D.key s k i) at g
  have b := D.outerKey (k,D.key s k i) g
  dsimp only at b
  have := D.sizes
  have z := D.slotFits u
  rcases D.freeWire s u with ⟨j,on,c⟩|⟨l,v,e⟩
  · have a := (D.enabled on).1
    unfold flank at a
    unfold channel at c
    omega
  rw [e] at b
  have p := D.pivotBounds z.1 z.2.1
  rcases b with ⟨eq,t⟩|⟨eq,t⟩|x|x
  · rw [eq] at t
    have y : i=0 := by unfold upright at eq;split at eq <;> omega
    subst i
    exact v (D.outerLeft u t)
  · rw [eq] at t
    have y : i=m-1 := by unfold upright at eq;split at eq <;> omega
    subst i
    exact l (D.outerRight u t)
  all_goals unfold upright at x; split at x <;> omega

theorem collisionFree (s : State) : Apart (D.vertical s) D.fixed :=
  (D.noArcs s).join (D.noWings s)

theorem marked (s : State) : Span r m a (D.network s) :=
  (D.set s).span.join D.fixedSpan (D.collisionFree s)

theorem regular (s : State) (p : Dot) (hp : Gnd r m a p) : Tally (D.network s p) 2 := by
  rcases p with ⟨k,i⟩
  exact ((D.collisionFree s).sum (D.vCount s k i) (D.allPaid k i hp)).eqv
    (fun _ => Iff.rfl) (by omega)

end Thin.Fold.Design
