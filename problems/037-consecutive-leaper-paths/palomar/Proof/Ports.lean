module

public import Proof.Coordinates

@[expose] public section

namespace Thin
open Site

/-- A family mark in the pair of levels at layer k. -/
def atLayer (a k x : Nat) := mark (k+(a+k+x)%2) x

/-- The ports here have the outermost mark, unlike the seams in Run. -/
structure Ports (r a k : Nat) (A : Trace Site) : Prop where
  left : A.Edge (atLayer a k 0) (aux k r)
  right : A.Edge (atLayer a k (4*r+1)) (aux k (3*r+1))

def Wide (r : Nat) (A : Trace Site) (i l x : Nat) : Prop :=
  A.Link (mark i x) (aux l (x+r+1)) (mark i (x+(2*r+2)))

def Offer (r a : Nat) (A : Trace Site) (i l : Nat) : Prop :=
  ∀ x, (x=r ∨ x+1=r) → (i+x)%2=a → Wide r A i l x

/-- A complete family strip on levels 0 through h, exposing both
    boundary ports on layer k, and one long link on each extreme level. -/
structure Block (r a h k : Nat) (A : Trace Site) : Prop where
  size : A.n = (h+1)*(4*r+2)
  strip : Strip r a 0 (4*r+2) h A
  ports : Ports r a k A
  upper : Offer r a A 0 0
  lower : Offer r a A h (h-1)

variable {r a h k p : Nat} {A B : Trace Site}

theorem first_half_inner (hr : 3 ≤ r) (a : Nat) :
    (half r a 0).list.Edge (top a (r-1)) (aux 0 (2*r)) := by
  have e := (half r a 0).paired (i:=r-1) (show r-1<2*r+1 by omega)
  change (half r a 0).list.Edge (top a (0+(r-1))) (aux 0 (0+jumpBack r (r-1))) at e
  rw [Nat.zero_add,Nat.zero_add,show jumpBack r (r-1)=2*r by unfold jumpBack; split <;> omega] at e
  exact e

theorem second_half_inner (hr : 3 ≤ r) (a : Nat) :
    (half r a (2*r+1)).list.Edge (top a (3*r+2)) (aux 0 (2*r+1)) := by
  have e := (half r a (2*r+1)).next (i:=r) (j:=r+1) (show r<2*r+1 by omega)
    (show r+1<2*r+1 by omega) (.inl rfl)
  simp only [half,show jumpBack r r = 0 by simp [jumpBack],Nat.add_zero,
    show 2*r+1+(r+1)=3*r+2 by omega] at e
  exact e

theorem block_base (hr : 3 ≤ r) (ha : a < 2) :
    ∃ A, Block r a 1 0 A := by
  have X := half_roof hr ha 0
  have Y := half_roof hr ha (2*r+1)
  have left : (half r a 0).list.Edge (top a r) (aux 0 (2*r)) := by
    simpa only [Nat.zero_add] using X.endPort
  have right : (half r a (2*r+1)).list.Edge (top a (3*r+1)) (aux 0 (2*r+1)) := by
    rw [← show 2*r+1+r=3*r+1 by omega]
    exact Y.startPort
  have strip : Strip r a 0 (2*r+1) 1 (half r a 0).list := by
    simpa only [Nat.zero_add] using X.strip
  obtain ⟨C,S⟩ := Trace.switch (by rw [X.size]; omega) (by rw [Y.size]; omega)
    (strip.disjoint Y.strip) left right
  have first : C.Link (top a r) (aux 0 (2*r+1)) (top a (3*r+2)) :=
    ⟨S.first,S.right (second_half_inner hr a) (by
      rintro (⟨e,_⟩|⟨e,_⟩)
      · have := (mark.inj e).2; omega
      cases e),by intro e; have := (mark.inj e).2; omega⟩
  have second : C.Link (top a (r-1)) (aux 0 (2*r)) (top a (3*r+1)) :=
    ⟨S.left (first_half_inner hr a) (by
      rintro (⟨e,_⟩|⟨e,_⟩)
      · have := (mark.inj e).2; omega
      cases e),S.second.symm,by intro e; have := (mark.inj e).2; omega⟩
  have offers (i : Nat) (hi : i ≤ 1) : Offer r a C i 0 := by
    intro x hx hp
    unfold Wide
    rcases hx with rfl | g
    · unfold top at first
      rw [show (a+x)%2=i by omega,show (a+(3*x+2))%2=i by omega] at first
      rw [show x+x+1=2*x+1 by omega,show x+(2*x+2)=3*x+2 by omega]
      exact first
    unfold top at second
    rw [show r-1=x by omega,show (a+x)%2=i by omega,show (a+(3*r+1))%2=i by omega] at second
    rw [show x+r+1=2*r by omega,show x+(2*r+2)=3*r+1 by omega]
    exact second
  refine ⟨C,⟨?_,?_,⟨?_,?_⟩,offers 0 (by decide),offers 1 (by decide)⟩⟩
  · rw [S.size,X.size,Y.size]
    omega
  · rw [← show 2*r+1+2*r+1=4*r+2 by omega]
    exact strip.merge Y.strip (by omega) (by omega) S
      (by simp only [Near,top,Reach]; omega) (by simp only [Near,top,Reach]; omega)
  · have e := S.left X.rim.1 (otherAux (by omega))
    simpa only [atLayer,top,Nat.zero_add,Nat.add_zero] using e
  have e := S.right Y.rim.2.1 (otherAux (by omega))
  rw [show 2*r+1+r=3*r+1 by omega,show 2*r+1+2*r=4*r+1 by omega] at e
  simpa only [atLayer,top,Nat.add_zero,Nat.zero_add] using e

/-- Horizontal links of the other possible length in the single-level cycle. -/
theorem wide_link (hr : 3 ≤ r) (k x : Nat) (hx : x+2 ≤ 2*r+p) (par : x%2=p) :
    Wide r (level r 0 k p).list (k+1) k x := by
  let D := level r 0 k p
  let i := x-p
  have hi : i < 2*r := by unfold i; omega
  have even : i%2=0 := by unfold i; omega
  have h : D.n=2*r+1 := rfl
  have m : D.mark i = mark (k+1) x := by
    change mark _ (0+stride r p i) = _
    rw [show 0+stride r p i=x by rw [stride,ite_eq_left even]; unfold i; omega]
  have t : D.aux i = aux k (x+r+1) := by
    change aux _ (0+middle r p i) = _
    rw [show 0+middle r p i=x+r+1 by rw [middle,ite_eq_left hi]; unfold i; omega]
  have m' : D.mark (i+1) = mark (k+1) (x+(2*r+2)) := by
    change mark _ (0+stride r p (i+1)) = _
    rw [show 0+stride r p (i+1)=x+(2*r+2) by rw [stride,ite_eq_right (by omega)]; unfold i; omega]
  have e := D.paired (i:=i) (by rw [h]; omega)
  have f := D.next (i:=i) (j:=i+1) (by rw [h]; omega) (by rw [h]; omega) (.inl rfl)
  rw [m,t] at e
  rw [m',t] at f
  exact ⟨e,f,by intro eq; have := (mark.inj eq).2; omega⟩

end Thin
