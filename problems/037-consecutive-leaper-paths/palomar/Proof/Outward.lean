module

public import Proof.Ports

@[expose] public section

namespace Thin
open Site

/-- Leave the two boundary marks of the starting band untouched. -/
def ExtendAt (r s t u v : Nat) :=
  (s=r ∧ t=r+1 ∧ u=0 ∧ v=2*r+2) ∨
  (s+1=r ∧ t+2=r ∧ u=2*r-1 ∧ v=4*r+1)

variable {r a k h s t u v p : Nat} {A B C : Trace Site}

theorem extend_at (hr : 3 ≤ r) (ha : a < 2) (h : Nat) :
    ∃ s t u v, ExtendAt r s t u v ∧ (h+s)%2 = a := by
  by_cases q : (h+r)%2 = a
  · exact ⟨r,r+1,0,2*r+2,.inl ⟨rfl,rfl,rfl,rfl⟩,q⟩
  exact ⟨r-1,r-2,2*r-1,4*r+1,.inr ⟨by omega,by omega,rfl,rfl⟩,by omega⟩

def LongWeave (r h s t u v : Nat) (A B C : Trace Site) :=
  Trace.Weave A B C
    (mark h s) (aux (h-1) (s+r+1)) (mark h (s+(2*r+2)))
    (mark (h+1) t) (aux h (t+r+1)) (mark (h+1) (t+(2*r+2)))
    (aux h u) (aux h v)

theorem make_wide (hr : 3 ≤ r) (par : (h+s)%2 = a) (X : ExtendAt r s t u v)
    (M : Block r a h k A) :
    ∃ C, LongWeave r h s t u v A (level r 0 h ((a+h+1)%2)).list C := by
  let p := (a+h+1)%2
  have hp : p = (a+h+1)%2 := rfl
  have L := make_circle hr (p:=p) (by omega) 0 h
  have dis : A.Apart (level r 0 h p).list := by
    intro x hu hv
    have e := M.strip.inside hu
    have f := L.inside hv
    cases x <;> simp only [Fits,InLevel] at e f <;> omega
  unfold ExtendAt at X
  have left := M.lower s (by omega) par
  have right := wide_link (p:=p) hr h t (by omega) (by omega)
  have fresh (j : Nat) (hj : j = u ∨ j = v) :
      (A.Has (aux h j) → aux h j = aux (h-1) (s+r+1)) ∧
      ((level r 0 h p).list.Has (aux h j) → aux h j = aux h (t+r+1)) := by
    constructor
    · intro mem
      have e := M.strip.inside mem
      simp only [Fits] at e
      omega
    intro mem
    have e := L.inside mem
    simp only [InLevel] at e
    exact congrArg (aux h) (by omega)
  exact Trace.weave dis left right
    (by rintro _ (rfl|rfl); exact fresh u (.inl rfl); exact fresh v (.inr rfl))
    (by intro e; have := (aux.inj e).2; omega)

theorem wide_strip (hr : 3 ≤ r) (ha : a < 2) (hp : p=(a+h+1)%2)
    (M : Strip r a 0 (4*r+2) h A) (L : Circle r 0 h p B)
    (X : ExtendAt r s t u v) (D : LongWeave r h s t u v A B C) :
    Strip r a 0 (4*r+2) (h+1) C := by
  unfold LongWeave at D
  unfold ExtendAt at X
  constructor
  · intro x hx
    rcases (D.mem _).1 hx with (⟨i,_⟩ | rfl) | (⟨i,_⟩ | rfl)
    · have q := M.inside i
      cases x <;> simp only [Fits] at q ⊢ <;> omega
    · simp only [Fits]; omega
    · have q := L.inside i
      cases x <;> simp only [Fits,InLevel] at q ⊢ <;> omega
    simp only [Fits]; omega
  · intro i x le lx ux par
    apply (D.mem _).2
    by_cases q : i≤h
    · exact .inl (.inl ⟨M.covers i x q lx ux par,by intro q; cases q⟩)
    have : i=h+1 := by omega
    subst i
    exact .inr (.inl ⟨L.covers x lx (by omega) (by omega),by intro q; cases q⟩)
  apply D.legal near_symm M.legal L.legal <;> simp [Near,Reach] <;> omega

theorem block_step (hr : 3 ≤ r) (ha : a < 2) (hh : 0 < h) (M : Block r a h k A) :
    ∃ C, Block r a (h+1) k C := by
  obtain ⟨s,t,u,v,X,par⟩ := extend_at hr ha h
  obtain ⟨C,D⟩ := make_wide hr par X M
  let p := (a+h+1)%2
  have hp : p=(a+h+1)%2 := rfl
  have L := make_circle hr (p:=p) (by omega) 0 h
  have F := wide_strip hr ha hp M.strip L X D
  unfold ExtendAt at X
  unfold LongWeave at D
  refine ⟨C,⟨?_,F,⟨?_,?_⟩,?_,?_⟩⟩
  · rw [D.size,M.size,Nat.succ_mul (h+1)]
    exact congrArg (fun x => (h+1)*(4*r+2)+x) L.size
  · exact D.left M.ports.left (by intro e; cases e) (by
      intro e; have := (aux.inj e).2; omega)
  · exact D.left M.ports.right (by intro e; cases e) (by
      intro e; have := (aux.inj e).2; omega)
  · intro x hx hpar
    obtain ⟨e,f,ne⟩ := M.upper x hx hpar
    have keep : aux 0 (x+r+1) ≠ aux (h-1) (s+r+1) := by
      intro e
      have := aux.inj e
      omega
    exact ⟨D.left e (by intro q; cases q) keep,D.left f (by intro q; cases q) keep,ne⟩
  intro x hx hpar
  obtain ⟨e,f,ne⟩ := wide_link (p:=p) hr h x (by omega) (by omega)
  have keep : aux h (x+r+1) ≠ aux h (t+r+1) := by
    intro e
    have := (aux.inj e).2
    omega
  exact ⟨D.right e (by intro q; cases q) keep,D.right f (by intro q; cases q) keep,ne⟩

theorem more_levels (hr : 3 ≤ r) (ha : a < 2) (hh : 0 < h) (M : Block r a h k A)
    (d : Nat) : ∃ C, Block r a (h+d) k C := by
  induction d with
  | zero => exact ⟨A,M⟩
  | succ d ih =>
    obtain ⟨B,H⟩ := ih
    exact block_step (h:=h+d) hr ha (by omega) H

end Thin
