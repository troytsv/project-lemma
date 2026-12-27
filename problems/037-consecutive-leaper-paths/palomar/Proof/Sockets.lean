module

public import Proof.Compass

@[expose] public section

namespace Thin.Crown
open ThinWrap

def used (h : Int) (E : Graph) (c : Corner) (s : Bool) :=
  E (atC h c s 1 2) (atC h c s 2 3)
def pass (h : Int) (E : Graph) (c : Corner) := used h E c false

namespace Layer
variable {h j i : Int} {A : Corner → Prop} {E : Graph} {p q : V}
variable {c : Corner} {s : Bool} (L : Layer h A E) (g : 3≤h)
include L

theorem top (z : Double E (atC h c s 0 j)) :
    E (atC h c s 0 j) (atC h c s 1 (j-1)) ∧ E (atC h c s 0 j) (atC h c s 1 (j+1)) := by
  apply paired z
  intro x e
  obtain ⟨v,w,rfl⟩ := locate h c s x
  have a := at_box.mp (L.step (L.rev e)).1
  have b := at_diag.mp (L.step e).2
  rw [at_eq,at_eq];omega

include g

theorem along (lo : 2≤j) (hi : j≤2*h-2) (b : j%2=1) (c : Corner) (s : Bool) :
    E (atC h c s 0 j) (atC h c s 1 (j-1)) ∧ E (atC h c s 0 j) (atC h c s 1 (j+1)) := by
  exact L.top (L.full (at_box.mpr (by omega))
    (fun t => by have := noEnd t;unfold side near at this;omega))

theorem closed (v : 2≤j) (u : j≤h) (t : j%2=0) (e : E (atC h c s 1 j) (atC h c s 2 i)) :
    j=2 := by
  by_cases b : j=2
  · exact b
  have f := (L.along g (j:=j-1) (by omega) (by omega) (by omega) c s).2
  have a := (L.along g (j:=j+1) (by omega) (by omega) (by omega) c s).1
  rw [show j-1+1=j by omega] at f
  rw [show j+1-1=j by omega] at a
  have z := L.limit (L.rev f) (L.rev a) (by rw [ne_eq,at_eq];omega) e
  rw [at_eq,at_eq] at z
  omega

theorem rim (c : Corner) (s : Bool) :
    E (atC h c s 1 2) (atC h c s 0 3) :=
  L.rev (L.along g (j:=3) (by decide) (by omega) (by decide) c s).1

theorem shadow (e : used h E c s) : ¬ E (atC h c s 0 1) (atC h c s 1 2) := by
  intro t
  have z := L.limit (L.rim g c s) e (by rw [ne_eq,at_eq];decide) (L.rev t)
  rw [at_eq,at_eq] at z;omega

theorem corner (e : used h E c s) : A c ∧ E (atC h c s 0 1) (atC h c s 1 0) := by
  have sh := L.shadow g e
  have a : A c := by
    by_cases y : A c
    · exact y
    have b : ¬End h A (atC h c s 0 1) := by
      rintro ⟨d,t,p,w⟩
      exact y ((at_unique (by omega) w).1.symm ▸ p)
    exact False.elim (sh (L.top (L.full (at_box.mpr (by omega)) b)).2)
  have w := L.edge g c s a
  obtain ⟨x,f,_⟩ := w
  obtain ⟨i,j,rfl⟩ := locate h c s x
  have t := at_diag.mp (L.step f).2
  have b := at_box.mp (L.step (L.rev f)).1
  have n : j≠2 := by intro eq;rw [show i=1 by omega,eq] at f;exact sh f
  have u : atC h c s i j=atC h c s 1 0 := at_eq.mpr (by omega)
  exact ⟨a,u ▸ f⟩

theorem both (e : used h E c s) : used h E c (!s) := by
  obtain ⟨a,t⟩ := L.corner g e
  have forbid1 : ¬E (atC h c (!s) 1 2) (atC h c (!s) 0 1) := by
    intro u
    have z := forbid (L.edge g c (!s) a)
      (show E (atC h c (!s) 0 1) (atC h c (!s) 1 0) by rw [at_swap,at_swap];exact L.rev t)
      (L.rev u)
    rw [at_eq] at z;omega
  have forbid2 : ¬E (atC h c (!s) 1 2) (atC h c (!s) 2 1) := by
    rw [at_swap,at_swap]
    intro u
    have z := L.limit (L.rim g c s) e (by rw [ne_eq,at_eq];decide) (L.rev u)
    rw [at_eq,at_eq] at z;omega
  have z : Double E (atC h c (!s) 1 2) :=
    L.full (at_box.mpr (by omega)) (by intro w;have := noEnd w;unfold side near at this;omega)
  apply (paired (x:=atC h c (!s) 0 3) (y:=atC h c (!s) 2 3) z ?_).2
  intro u w
  obtain ⟨i,j,rfl⟩ := locate h c (!s) u
  have d := at_diag.mp (L.step w).2
  have bad : j≠1 := by
    intro p;subst j
    rcases (show i=0 ∨ i=2 by omega) with rfl|rfl
    · exact forbid1 w
    exact forbid2 w
  rw [at_eq,at_eq];omega

theorem route (c : Corner) (s : Bool) : used h E c s ↔ pass h E c := by
  cases s
  · exact Iff.rfl
  exact ⟨L.both g (s:=true),L.both g (s:=false)⟩

theorem send (pin : deep h p) (out : ¬deep h q) (e : E p q) :
    ∃ c s, pass h E c ∧ p=atC h c s 2 3 ∧ q=atC h c s 1 2 := by
  obtain ⟨c,s,i,j,rfl,rfl,lo,hi,t,w,x⟩ :=
    spine g (L.step (L.rev e)).1 pin (L.step (L.rev e)).2 out
  have b := L.closed g lo hi t (L.rev e)
  subst j
  have z : i=3 := by omega
  subst i
  exact ⟨c,s,(L.route g c s).mp (L.rev e),rfl,rfl⟩

end Layer
end Thin.Crown
