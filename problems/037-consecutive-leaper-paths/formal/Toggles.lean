/- Simultaneous choices of the corner witnesses on a physical route.
   Only the selected stairs move. Each new witness records its own bit. -/
module

public import Shadow
public import GemRoute
public import SwitchLaw

@[expose] public section

namespace Thin.Gem
open ThinWrap

theorem vary {r : Int} {Q : Thin.Trace V} {I : Type} (hr : 3≤r) (h : Route r Q)
    (f : I → V) (inj : ∀ i j, f i=f j → i=j) (ok : ∀ i, usable r (f i))
    (hit : ∀ i, Q.Has (stair r (f i))) (miss : ∀ i, ¬ Q.Has (spare r (f i)))
    (b : I → Bool) :
    ∃ T : Thin.Trace V, T.n=Q.n ∧ Route r T ∧
      (∀ i, T.Has (spare r (f i)) ↔ b i=true) ∧
      (hop r Q.last Q.first → hop r T.last T.first) ∧
      ((∀ i, stair r (f i)≠Q.first ∧ stair r (f i)≠Q.last) →
        T.first=Q.first ∧ T.last=Q.last) := by
  classical
  let active (x : V) := ∃ i, x=stair r (f i) ∧ b i=true
  let g (x : V) := if active x then twin r x else x
  have effect (x : V) : g x=x ∨
      ∃ i, x=stair r (f i) ∧ b i=true ∧ g x=spare r (f i) := by
    by_cases a : active x
    · have e : g x=twin r x := ite_eq_left a
      obtain ⟨i,u,t⟩ := a
      exact .inr ⟨i,u,t,e.trans (congrArg (twin r) u)⟩
    exact .inl (ite_eq_right a)
  have decode (i j : I) (eq : spare r (f i)=spare r (f j)) : i=j :=
    inj i j (spare_inj hr (ok i).1 (ok j).1 eq)
  have distinct : ∀ ⦃x y⦄, Q.Has x → Q.Has y → g x=g y → x=y := by
    intro x y hx hy eq
    rcases effect x with ex | ⟨i,xi,_,ex⟩ <;> rcases effect y with ey | ⟨j,yj,_,ey⟩
    · exact ex.symm.trans (eq.trans ey)
    · have t := ex.symm.trans (eq.trans ey)
      exact (miss j (t ▸ hx)).elim
    · have t := ey.symm.trans (eq.symm.trans ex)
      exact (miss i (t ▸ hy)).elim
    have same := decode i j (ex.symm.trans (eq.trans ey))
    rw [xi,yj,same]
  have inside {x : V} (hx : Q.Has x) : within r (g x) := by
    rcases effect x with e | ⟨i,_,_,e⟩
    · rw [e]
      exact h.1 hx
    rw [e]
    exact (spare_ok hr (ok i).1).1
  have one {x y : V} (hy : within r y) (e : hop r x y) : hop r (g x) y := by
    rcases effect x with t | ⟨i,xi,_,t⟩
    · rwa [t]
    rw [t]
    rw [xi] at e
    exact spare_step hr (ok i).1 hy e
  have both {x y : V} (hx : Q.Has x) (hy : Q.Has y) (e : hop r x y) :
      hop r (g x) (g y) :=
    (one (inside hx) (one (h.1 hy) e).flip).flip
  refine ⟨Q.map g distinct,rfl,?_,?_,?_,?_⟩
  · constructor
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := Trace.map_has.mp hp
      exact inside hx
    rintro p q ⟨i,j,hi,hj,near,rfl,rfl⟩
    have e : Q.Step (Q.f i) (Q.f j) := ⟨i,j,hi,hj,near,rfl,rfl⟩
    exact both e.edge.left e.edge.right (h.2 e)
  · intro i
    rw [Trace.map_has]
    constructor
    · rintro ⟨x,hx,e⟩
      rcases effect x with t | ⟨j,_,bj,t⟩
      · have eq := t.symm.trans e
        exact (miss i (eq ▸ hx)).elim
      exact (decode j i (t.symm.trans e)) ▸ bj
    intro bi
    have chosen : active (stair r (f i)) := ⟨i,rfl,bi⟩
    have e : g (stair r (f i))=twin r (stair r (f i)) := ite_eq_left chosen
    exact ⟨_,hit i,e⟩
  · exact both Q.end_mem Q.begin_mem
  intro keep
  have first : ¬ active Q.first := fun ⟨i,e,_⟩ => (keep i).1 e.symm
  have last : ¬ active Q.last := fun ⟨i,e,_⟩ => (keep i).2 e.symm
  change g Q.first=Q.first ∧ g Q.last=Q.last
  exact ⟨ite_eq_right first,ite_eq_right last⟩

end Thin.Gem
