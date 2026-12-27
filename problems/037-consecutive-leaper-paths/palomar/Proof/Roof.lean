module

public import Proof.Alternating

@[expose] public section

namespace Thin
open Site

def top (a x : Nat) := mark ((a+x)%2) x
def jumpBack (r i : Nat) := if i < r then i+r+1 else i-r

/-- Read mark columns in increasing order. The intervening columns run from
    r+1 through 2r and then from 0 through r. -/
def half (r a b : Nat) : Alternating Site where
  n := 2*r+1
  mark i := top a (b+i)
  aux i := aux 0 (b+jumpBack r i)
  pos := by omega
  marks := by
    intro i j _ _ e
    simp only [top,mark.injEq] at e
    omega
  auxs := by
    intro i j hi hj e
    simp only [jumpBack,aux.injEq] at e
    split at e <;> split at e <;> omega
  separate := by intros; simp [top]

structure Roof (r a b : Nat) (A : Trace Site) : Prop where
  size : A.n = 2*(2*r+1)
  strip : Strip r a b (b+2*r+1) 1 A
  startPort : A.Edge (top a (b+r)) (aux 0 b)
  endPort : A.Edge (top a (b+r)) (aux 0 (b+2*r))
  rim : A.Link (top a b) (aux 0 (b+r)) (top a (b+2*r))

variable {r a b : Nat}

theorem half_roof (hr : 3 ≤ r) (ha : a < 2) (b : Nat) :
    Roof r a b (half r a b).list := by
  let D := half r a b
  have two : D.n = 2*r+1 := rfl
  have m (i : Nat) : D.mark i = top a (b+i) := rfl
  have t (i : Nat) : D.aux i = aux 0 (b+jumpBack r i) := rfl
  refine ⟨rfl,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro u h
    obtain ⟨i,hi,e⟩ := D.contains.1 h
    rw [two] at hi
    rw [m,t] at e
    rcases e with rfl | rfl
    · simp only [top,Fits]
      omega
    simp only [Fits,jumpBack]
    split <;> omega
  · intro i x hi lx ux par
    apply D.contains.2
    refine ⟨x-b,by rw [two]; omega,.inl ?_⟩
    rw [m]
    simp only [top,mark.injEq]
    omega
  · apply D.legal near_symm
    · intro i hi
      rw [two] at hi
      rw [m,t]
      simp only [top,Near,Reach,jumpBack]
      split <;> omega
    intro i j hi hj h
    rw [two] at hi hj
    unfold Alternating.Follow at h
    rw [two] at h
    rw [m,t]
    simp only [top,Near,Reach,jumpBack]
    split <;> omega
  · have h := D.paired (i := r) (by rw [two]; omega)
    rw [m,t,show jumpBack r r = 0 by simp [jumpBack], Nat.add_zero] at h
    exact h
  · have h := D.next (i := r-1) (j := r) (by rw [two]; omega) (by rw [two]; omega)
        (.inl (by omega))
    rw [m,t,show jumpBack r (r-1) = 2*r by unfold jumpBack; split <;> omega] at h
    exact h
  have z : jumpBack r (2*r) = r := by unfold jumpBack; split <;> omega
  have e := D.paired (i := 2*r) (by rw [two]; omega)
  have f := D.next (i := 2*r) (j := 0) (by rw [two]; omega) D.pos (.inr ⟨rfl,rfl⟩)
  rw [m,t,z] at e f
  rw [Nat.add_zero] at f
  exact ⟨f,e,by intro h; unfold top at h; injection h; omega⟩

/-- One designated edge at each free boundary of a strip. -/
structure Seams (r a lo hi : Nat) (A : Trace Site) : Prop where
  startPort : A.Edge (top a (lo+r)) (aux 0 lo)
  endPort : A.Edge (top a (hi-(r+1))) (aux 0 (hi-1))

/-- The left rim has even columns and the right rim odd columns, since b is even. -/
structure PairRoof (r a b : Nat) (A : Trace Site) : Prop where
  size : A.n = (1+1)*(4*r+2)
  strip : Strip r a b (b+(4*r+2)) 1 A
  seam : Seams r a b (b+(4*r+2)) A
  left : A.Link (mark a b) (aux 0 (b+r)) (mark a (b+2*r))
  right : A.Link (mark (1-a) (b+2*r+1)) (aux 0 (b+3*r+1)) (mark (1-a) (b+4*r+1))

theorem otherAux {i j x y u v : Nat} (h : u ≠ v) :
    ¬ Ends (mark i x) (aux 0 u) (mark j y) (aux 0 v) := by
  rintro (⟨_,k⟩ | ⟨k,_⟩)
  · exact h (aux.inj k).2.symm
  cases k

theorem join_roofs (hr : 3 ≤ r) (ha : a < 2) (hb : b%2=0) :
    ∃ A, PairRoof r a b A := by
  let c := b+2*r+1
  have hc : c = b+2*r+1 := rfl
  have X := half_roof hr ha b
  have Y := half_roof hr ha c
  obtain ⟨C,S⟩ := Trace.switch (by rw [X.size]; omega) (by rw [Y.size]; omega)
    (X.strip.disjoint Y.strip) X.endPort Y.startPort
  have wh : c + 2*r + 1 = b+(4*r+2) := by omega
  have e : Near r (top a (b+r)) (aux 0 c) := by
    simp only [top,Near,Reach]
    omega
  have f : Near r (aux 0 (b+2*r)) (top a (c+r)) := by
    simp only [top,Near,Reach]
    omega
  refine ⟨C,by
    constructor
    · rw [S.size,X.size,Y.size]
      omega
    · rw [← wh]
      exact X.strip.merge Y.strip (by omega) (by omega) S e f
    · constructor
      · exact S.left X.startPort (otherAux (by omega))
      rw [show b+(4*r+2)-(r+1) = c+r by omega,show b+(4*r+2)-1 = c+2*r by omega]
      exact S.right Y.endPort (otherAux (by omega))
    · have h : C.Link (top a b) (aux 0 (b+r)) (top a (b+2*r)) :=
        ⟨S.left X.rim.1 (otherAux (by omega)),
          S.left X.rim.2.1 (otherAux (by omega)),X.rim.2.2⟩
      unfold top at h
      rw [show (a+b)%2=a by omega,show (a+(b+2*r))%2=a by omega] at h
      exact h
    have h : C.Link (top a c) (aux 0 (c+r)) (top a (c+2*r)) :=
      ⟨S.right Y.rim.1 (otherAux (by omega)),
        S.right Y.rim.2.1 (otherAux (by omega)),Y.rim.2.2⟩
    unfold top at h
    rw [show (a+c)%2=1-a by omega,show (a+(c+2*r))%2=1-a by omega,
      show c+r=b+3*r+1 by omega,show c+2*r=b+4*r+1 by omega] at h
    exact h⟩

end Thin
