module

public import Proof.Vertical

@[expose] public section

namespace Thin.Fold.Design
variable {r m a k i j : Int} (D : Design r m a) {s : State}

def edgeSet (r m a k i x w : Int) : Prop :=
  Key r m (k,w) ∧ Leg r a (k,i) (k,w) ∧ Leg r a (k+1,x) (k,w)

theorem diagonal (u : D.slot k i) (w : flank r m j) (t : (i=j ∨ i=j-1)) :
    edgeSet r m a k i (2*j-1-i) (lane r a k i j) := by
  have := D.slotFits u
  have := D.sizes
  unfold flank at w
  simp only [edgeSet,Key,Leg,col,lane]
  split <;> split <;> split <;> omega

theorem barEdge (u : D.slot k i) : edgeSet r m a k i i (D.upright k i) := by
  have := D.slotFits u
  have := D.sizes
  simp only [edgeSet,Key,Leg,col,upright]
  split <;> split <;> split <;> omega

theorem crossEdge (s : State) (u : D.slot k i) :
    edgeSet r m a k i (D.dest s k i) (D.key s k i) := by
  by_cases a : D.onAt s k i
  · rw [(D.turnR a).1,(D.turnR a).2,show i-1=2*i-1-i by omega]
    exact D.diagonal u (D.enabled a).1 (.inl rfl)
  by_cases b : D.onAt s k (i+1)
  · have t := D.turnL b
    rw [show i+1-1=i by omega] at t
    rw [t.1,t.2]
    have d := D.diagonal u (D.enabled b).1 (.inr (by omega))
    rwa [show 2*(i+1)-1-i=i+1 by omega] at d
  rw [(D.straight a b).1,(D.straight a b).2]
  exact D.barEdge u

theorem set (s : State) :
    Batch r m a (fun t : Dot => D.slot t.1 t.2) id
      (fun t => (t.1+1,D.dest s t.1 t.2)) (fun t => (t.1,D.key s t.1 t.2)) := by
  constructor
  · rintro ⟨k,i⟩ ⟨l,j⟩ v w e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,h⟩ := e
    exact Prod.ext rfl (D.address v w h)
  rintro ⟨k,i⟩ v
  have := D.sizes
  have t := D.slotFits v
  have z := D.slotFits (D.slotFlip (s:=s) v)
  dsimp only at t z
  refine ⟨?_,?_,?_,D.crossEdge s v⟩
  · simp only [id,Gnd];omega
  · simp only [Gnd];omega
  intro eq
  have h := congrArg Prod.fst eq
  dsimp at h;omega

theorem vCount (s : State) (k i : Int) : Tally (D.vertical s (k,i)) (D.needed k i) := by
  apply (D.set s).count
  let x : Dot := (k-1,D.dest s (k-1) i)
  have A := Tally.flag (P:=fun z : Dot => D.slot (k-1) i ∧ z=x)
    (B:=D.slot (k-1) i) x (fun _ => Iff.rfl)
  have B := Tally.flag (P:=fun z : Dot => D.slot k i ∧ z=(k,i))
    (B:=D.slot k i) (k,i) (fun _ => Iff.rfl)
  apply (A.add B (by
    rintro z ⟨_,rfl⟩ ⟨_,h⟩
    have g := congrArg Prod.fst h
    dsimp only [x] at g
    omega)).eqv _ rfl
  rintro ⟨l,j⟩
  simp only [x,id,Prod.mk.injEq]
  constructor
  · rintro (⟨g,rfl,rfl⟩|⟨g,rfl,rfl⟩)
    · exact ⟨D.slotFlip g,.inr ⟨by omega,(D.invol _ _ _).symm⟩⟩
    exact ⟨g,.inl ⟨rfl,rfl⟩⟩
  rintro ⟨g,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact .inr ⟨g,rfl,rfl⟩
  rw [show l+1-1=l by omega,D.invol]
  exact .inl ⟨D.slotFlip g,rfl,rfl⟩

theorem up {s : State} (h : D.slot k i) :
    D.vertical s (k,i) (k,D.key s k i) := ⟨(k,i),h,.inl rfl,rfl⟩

theorem down {s : State} (h : D.slot k i) :
    D.vertical s (k+1,D.dest s k i) (k,D.key s k i) := ⟨(k,i),h,.inr rfl,rfl⟩

end Thin.Fold.Design
