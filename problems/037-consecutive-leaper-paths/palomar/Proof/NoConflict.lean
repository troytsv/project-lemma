module

public import Proof.PathsDown

@[expose] public section

namespace Thin.Fold

namespace Cap
variable {r m d j : Int} (C : Cap r m)

theorem avoids (t : C.turn d j) (b : C.cross j) (z : d=0) : False := by
  have := C.edges
  unfold turn at t; unfold cross at b
  omega

theorem outerTouch (hi : m≤2*r) (p : Int) (t : C.turn d j)
    (on : p=C.l+d)
    (g : (j≤p ∧ ¬C.hole d j) ∨ (p<j-1 ∧ ¬C.hole d (j-1))) :
    d=0 ∧ ((j≤p ∧ C.cross (j+1)) ∨ (p<j-1 ∧ C.cross (j-1))) := by
  have := C.edges
  unfold turn at t
  unfold hole at g
  unfold cross
  omega

end Cap

namespace Design
variable {r m a k j i : Int} (D : Design r m a) {s : State}

theorem noTurn (h : D.onAt s k j) :
    ¬D.T.turn k j ∧ ¬D.B.turn (r-1-k) j := by
  have := D.sizes
  have t := D.T.edges
  have b := D.B.edges
  have := D.extra
  have := D.B.gap
  have := D.T.close
  have := D.B.close
  rcases h with (⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩)|⟨u,_⟩
  · refine ⟨fun h => D.T.avoids h g rfl,?_⟩
    intro h
    have := D.B.deep D.lower D.upper h
    omega
  · refine ⟨?_,fun h => D.B.avoids h g (by omega)⟩
    intro h
    have := D.T.deep D.lower D.upper h
    omega
  · have := D.L.detour g;unfold Cap.turn;omega
  · have := D.R.detour g;unfold Cap.turn;omega
  unfold freeTurn band at u
  unfold Cap.turn
  omega

theorem conflictsTop (h : D.slot k i) (l : ¬D.onAt s k i) (v : ¬D.onAt s k (i+1)) :
    ¬ D.T.turn k (D.upright k i) := by
  intro t
  have fit := D.T.deep D.lower D.upper t
  have p : D.pivot k=D.T.l+k := by unfold pivot;rw [ite_eq_left fit.2.2.1]
  have g := (D.noHoles h).1
  unfold upright at t
  split at t
  · next e =>
    obtain ⟨rfl,u⟩ := D.T.outerTouch D.upper _ t p (.inl ⟨e,g⟩)
    exact v (.inl (.inl ⟨rfl,u.resolve_right (fun a => by omega) |>.2⟩))
  · next e =>
    have q := D.T.outerTouch D.upper _ t p (.inr ⟨by omega,by simpa using g⟩)
    rw [show i+1-1=i by omega] at q
    exact l (.inl (.inl ⟨q.1,(q.2.resolve_left (fun a => by omega)).2⟩))

theorem conflictsBot (h : D.slot k i) (l : ¬D.onAt s k i) (v : ¬D.onAt s k (i+1)) :
    ¬ D.B.turn (r-1-k) (D.upright k i) := by
  intro t
  have fit := D.B.deep D.lower D.upper t
  have := D.capacity k
  have p : D.pivot k=D.B.l+(r-1-k) := by
    unfold pivot; rw [ite_eq_right (by omega),ite_eq_left fit.2.2.1]
  have g := (D.noHoles h).2
  unfold upright at t
  split at t
  · next e =>
    obtain ⟨d,u⟩ := D.B.outerTouch D.upper _ t p (.inl ⟨e,g⟩)
    exact v (.inl (.inr (.inl ⟨by omega,(u.resolve_right (fun a => by omega)).2⟩)))
  · next e =>
    have q := D.B.outerTouch D.upper _ t p (.inr ⟨by omega,by simpa using g⟩)
    rw [show i+1-1=i by omega] at q
    exact l (.inl (.inr (.inl ⟨by omega,(q.2.resolve_left (fun a => by omega)).2⟩)))

theorem freeWire (s : State) (_h : D.slot k i) :
    (∃ j, D.onAt s k j ∧ channel r j (D.key s k i)) ∨
    (¬D.onAt s k i ∧ ¬D.onAt s k (i+1) ∧ D.key s k i=D.upright k i) := by
  by_cases l : D.onAt s k i
  · left; rw [(D.turnR l).2];exact ⟨i,l,laneChannel _ _ _ _ _⟩
  by_cases v : D.onAt s k (i+1)
  · left; unfold key; rw [ite_eq_right l,ite_eq_left v]
    exact ⟨i+1,v,laneChannel _ _ _ _ _⟩
  exact .inr ⟨l,v,(D.straight l v).2⟩

theorem noArcs (s : State) : Apart (D.vertical s) D.horizontal := by
  intro q h g
  obtain ⟨⟨k,i⟩,u,rfl⟩ := Batch.uses.mp h
  change D.slot k i at u
  have b : D.T.turn k (D.key s k i) ∨ D.B.turn (r-1-k) (D.key s k i) := D.arcKey g
  rcases D.freeWire s u with ⟨j,on,c⟩|⟨l,v,e⟩
  · have a : 1≤D.key s k i ∧ D.key s k i<m := by unfold Cap.turn at b;omega
    have z := (D.enabled on).1
    have eq : D.key s k i=j := by
      have := D.upper
      unfold flank at z; unfold channel at c;omega
    rw [eq] at b
    exact b.elim (D.noTurn on).1 (D.noTurn on).2
  rw [e] at b
  exact b.elim (D.conflictsTop u l v) (D.conflictsBot u l v)

end Design
end Thin.Fold
