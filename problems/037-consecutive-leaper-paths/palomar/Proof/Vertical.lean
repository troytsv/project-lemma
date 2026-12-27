module

public import Proof.Gears

@[expose] public section

namespace Thin.Fold

/-- Every auxiliary on a crossed interface has that interface as its
    residue modulo 2r+1. Only one of the two is translated. -/
def channel (r j y : Int) := y=j ∨ y=j+2*r+1 ∨ y=j-2*r-1

def lane (r a k i j : Int) : Int :=
  if (k+i)%2=a then (if j≤r then j else j-2*r-1)
  else (if j≤r then j+2*r+1 else j)

theorem laneSwap (r a k j : Int) (lo : 0≤a) (hi : a≤1) : lane r a k (j-1) j ≠ lane r a k j j := by
  unfold lane
  split <;> split <;> split <;> omega

theorem laneChannel (r a k i j : Int) : channel r j (lane r a k i j) := by
  unfold channel lane;split <;> split <;> omega

namespace Design
variable {r m a k i j : Int} (D : Design r m a)

def pivot (k : Int) :=
  if 2*k<D.T.h-D.T.l then D.T.l+k
  else if 2*(r-1-k)<D.B.h-D.B.l then D.B.l+(r-1-k)
  else r

def upright (k i : Int) := if i≤D.pivot k then i else i+1

def dest (s : State) (k i : Int) : Int :=
  if D.onAt s k i then i-1 else if D.onAt s k (i+1) then i+1 else i

def key (s : State) (k i : Int) : Int :=
  if D.onAt s k i then lane r a k i i else
  if D.onAt s k (i+1) then lane r a k i (i+1) else D.upright k i

def vertical (s : State) :=
  bind (fun t : Dot => D.slot t.1 t.2) id
    (fun t => (t.1+1,D.dest s t.1 t.2)) (fun t => (t.1,D.key s t.1 t.2))

def network (s : State) := either (D.vertical s) D.fixed

variable {s : State}

theorem turnR (h : D.onAt s k j) :
    D.dest s k j=j-1 ∧ D.key s k j=lane r a k j j := by
  simp [dest,key,h]

theorem turnL (h : D.onAt s k j) :
    D.dest s k (j-1)=j ∧ D.key s k (j-1)=lane r a k (j-1) j := by
  have n : ¬ D.onAt s k (j-1) := fun d => (D.spread d h) (by omega)
  simp [dest,key,n,h]

theorem straight (l : ¬ D.onAt s k i) (h : ¬ D.onAt s k (i+1)) :
    D.dest s k i=i ∧ D.key s k i=D.upright k i := by simp [dest,key,l,h]

theorem slotFlip (h : D.slot k i) : D.slot k (D.dest s k i) := by
  unfold dest
  split
  · next d => exact (D.enabled d).2.1
  split
  · next d => exact (D.enabled d).2.2
  exact h

theorem invol (s : State) (k i : Int) : D.dest s k (D.dest s k i)=i := by
  by_cases e : D.onAt s k i
  · rw [(D.turnR e).1,(D.turnL e).1]
  by_cases f : D.onAt s k (i+1)
  · have b := D.turnL f
    rw [show i+1-1=i by omega] at b
    rw [b.1,(D.turnR f).1];omega
  rw [(D.straight e f).1,(D.straight e f).1]

theorem code (s : State) (k i : Int) :
    (channel r i (D.key s k i) ∧ (D.onAt s k i ∨ i≤D.pivot k)) ∨
    (channel r (i+1) (D.key s k i) ∧ (D.onAt s k (i+1) ∨ D.pivot k<i)) := by
  unfold key
  split
  · next t => exact .inl ⟨laneChannel _ _ _ _ _,.inl t⟩
  split
  · next t => exact .inr ⟨laneChannel _ _ _ _ _,.inl t⟩
  unfold upright
  split
  · next h => exact .inl ⟨.inl rfl,.inr h⟩
  exact .inr ⟨.inl rfl,.inr (by omega)⟩

theorem address {s : State} (hi : D.slot k i) (hj : D.slot k j)
    (eq : D.key s k i = D.key s k j) : i=j := by
  have range := D.sizes
  have si := D.slotFits hi
  have sj := D.slotFits hj
  have a := D.code s k i
  have b := D.code s k j
  have different (l : Int) (z : D.onAt s k l) :
      D.key s k (l-1) ≠ D.key s k l := by
    rw [(D.turnL z).2,(D.turnR z).2]
    exact laneSwap _ _ _ _ D.colour D.shade
  rcases a with ⟨p,t⟩|⟨p,t⟩ <;> rcases b with ⟨q,u⟩|⟨q,u⟩ <;> unfold channel at p q
  · omega
  · have e : j=i-1 := by omega
    by_cases z : D.onAt s k i
    · exact False.elim (different i z (e ▸ eq.symm))
    rw [show j+1=i by omega] at u
    have := u.resolve_left z
    have := t.resolve_left z
    omega
  · have e : i=j-1 := by omega
    by_cases z : D.onAt s k j
    · exact False.elim (different j z (e ▸ eq))
    rw [show i+1=j by omega] at t
    have := t.resolve_left z
    have := u.resolve_left z
    omega
  omega

theorem pivotBounds (lo : 0≤k) (hi : k<r) : 0≤D.pivot k ∧ D.pivot k≤m-2 := by
  have := D.sizes
  have := D.T.edges
  have := D.B.edges
  unfold pivot
  split;omega
  split <;> omega

end Design
end Thin.Fold
