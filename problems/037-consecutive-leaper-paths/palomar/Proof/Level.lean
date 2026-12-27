module

public import Proof.Alternating

@[expose] public section

namespace Thin
open Site

/-- Read the new level without multiplication modulo 2r+1.
    Marks at even indices are on the left half, odd indices on the right. -/
def stride (r p i : Nat) := if i%2=0 then i+p else i+2*r+1+p
def middle (r p i : Nat) := if i < 2*r then i+r+1+p else r+p

def level (r b k p : Nat) : Alternating Site where
  n := 2*r+1
  mark i := mark (k+1) (b+stride r p i)
  aux i := aux k (b+middle r p i)
  pos := by omega
  marks := by
    intro i j hi hj e
    simp only [stride, mark.injEq] at e
    split at e <;> split at e <;> omega
  auxs := by
    intro i j hi hj e
    simp only [middle, aux.injEq] at e
    split at e <;> split at e <;> omega
  separate := by intros; simp

def InLevel (r b k p : Nat) : Site → Prop
  | mark i x => i = k+1 ∧ b ≤ x ∧ x < b+(4*r+2) ∧ (x-b)%2=p
  | aux l y => l = k ∧ b+r+p ≤ y ∧ y ≤ b+3*r+p

structure Circle (r b k p : Nat) (C : Trace Site) : Prop where
  size : C.n = 4*r+2
  inside : ∀ ⦃u⦄, C.Has u → InLevel r b k p u
  covers : ∀ x, b ≤ x → x < b+(4*r+2) → (x-b)%2=p → C.Has (mark (k+1) x)
  legal : ∀ ⦃x y⦄, C.Edge x y → Near r x y
  links : ∀ x, x ≤ 2*r+p → x%2 = p →
    C.Link (mark (k+1) (b+x)) (aux k (b+x+r)) (mark (k+1) (b+x+2*r))

variable {r b k p : Nat}

theorem circle_links (hr : 3 ≤ r) (x : Nat) (hx : x ≤ 2*r+p) (par : x%2 = p) :
    (level r b k p).list.Link (mark (k+1) (b+x)) (aux k (b+x+r)) (mark (k+1) (b+x+2*r)) := by
  let D := level r b k p
  have h : D.n = 2*r+1 := rfl
  have m (i : Nat) : D.mark i = mark (k+1) (b+stride r p i) := rfl
  have t (i : Nat) : D.aux i = aux k (b+middle r p i) := rfl
  have ne : mark (k+1) (b+x) ≠ mark (k+1) (b+x+2*r) := by
    intro eq
    have := (mark.inj eq).2
    omega
  by_cases z : x = p
  · have e := D.paired (i:=2*r) (by rw [h]; omega)
    have f := D.next (i:=2*r) (j:=0) (by rw [h]; omega) D.pos (.inr ⟨rfl,rfl⟩)
    have mid : b+middle r p (2*r)=b+x+r := by unfold middle; split <;> omega
    rw [m,t,mid,show b+stride r p (2*r)=b+x+2*r by unfold stride; split <;> omega] at e
    rw [m,t,mid,show b+stride r p 0=b+x by unfold stride; split <;> omega] at f
    exact ⟨f,e,ne⟩
  let i := x-p-1
  have li : i < 2*r := by unfold i; omega
  have up : i+1+p=x := by unfold i; omega
  have odd : i%2=1 := by omega
  have e := D.paired (i:=i) (by rw [h]; omega)
  have f := D.next (i:=i) (j:=i+1) (by rw [h]; omega) (by rw [h]; omega) (.inl rfl)
  have mid : b+middle r p i=b+x+r := by unfold middle; split <;> omega
  rw [m,t,mid,show b+stride r p i=b+x+2*r by unfold stride; split <;> omega] at e
  rw [m,t,mid,show b+stride r p (i+1)=b+x by unfold stride; split <;> omega] at f
  exact ⟨f,e,ne⟩

theorem make_circle (hr : 3 ≤ r) (hp : p < 2) (b k : Nat) :
    Circle r b k p (level r b k p).list := by
  let D := level r b k p
  have h : D.n = 2*r+1 := rfl
  have m (i : Nat) : D.mark i = mark (k+1) (b+stride r p i) := rfl
  have t (i : Nat) : D.aux i = aux k (b+middle r p i) := rfl
  refine ⟨show 2*(2*r+1)=4*r+2 by omega,?_,?_,?_,circle_links hr⟩
  · intro v hv
    obtain ⟨i,hi,e⟩ := D.contains.1 hv
    rw [h] at hi
    rw [m,t] at e
    rcases e with rfl | rfl
    · simp only [InLevel,stride,true_and]
      split <;> omega
    simp only [InLevel,middle,true_and]
    split <;> omega
  · intro x lx ux par
    apply D.contains.2
    by_cases left : x ≤ b+2*r+p
    · let i := x-b-p
      have e : i%2=0 := by unfold i; omega
      refine ⟨i,by rw [h]; unfold i; omega,.inl ?_⟩
      rw [m,show b+stride r p i=x by rw [stride,ite_eq_left e]; unfold i; omega]
    let i := x-b-p-(2*r+1)
    have o : i%2≠0 := by unfold i; omega
    refine ⟨i,by rw [h]; unfold i; omega,.inl ?_⟩
    rw [m,show b+stride r p i=x by rw [stride,ite_eq_right o]; unfold i; omega]
  apply D.legal near_symm
  · intro i hi
    rw [h] at hi
    rw [m,t]
    simp only [Near,Reach,stride,middle]
    split <;> split <;> omega
  intro i j hi hj d
  unfold Alternating.Follow at d
  rw [h] at hi hj d
  rw [m,t]
  simp only [Near,Reach,stride,middle]
  split <;> split <;> omega

end Thin
