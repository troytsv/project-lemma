module

public import Proof.Gems
public import Proof.ThreadIn
public import Proof.LinearRope

@[expose] public section
namespace Thin.Gem
open ThinWrap

abbrev Mask := V → Prop
abbrev Wing := Int → V → Prop

def sector (a : Int) (W : Mask) : Wing := fun b p => b=a ∧ W p
def blanks : Mask := fun _ => False
def absent : Wing := fun _ _ => False
def either (A B : Mask) : Mask := fun p => A p ∨ B p
def extend (F G : Wing) : Wing := fun a p => F a p ∨ G a p
def split (A B : Mask) := ∀ p, A p → B p → False
def free (F G : Wing) := ∀ a p, F a p → G a p → False

structure Follows (r : Int) (A : Mask) (F : Wing) (s t : Node) (T : Trace Node) : Prop where
  src : T.first=s
  dst : T.last=t
  bases : ∀ p, T.Has (.base p) ↔ A p
  joins : ∀ p, T.Has (.via p) ↔ A p ∧ source r p
  sides : ∀ a p, T.Has (.port a p) ↔ F a p
  moves : ∀ ⦃u v⦄, T.Step u v → link r u v

def Arc (r : Int) (A : Mask) (F : Wing) (s t : Node) : Prop := ∃ T, Follows r A F s t T

variable {r a : Int} {A B : Mask} {F G : Wing} {s t u v : Node}

theorem Arc.reverse (p : Arc r A F s t) : Arc r A F t s := by
  obtain ⟨T,h⟩ := p
  obtain ⟨Q,l,g,mem,step⟩ := T.backwards
  exact ⟨Q,⟨l.trans h.dst,g.trans h.src,fun x => (mem _).trans (h.bases x),
    fun x => (mem _).trans (h.joins x),fun b x => (mem _).trans (h.sides b x),
    fun _ _ j => h.moves ((step _ _).1 j)⟩⟩

theorem Arc.change (p : Arc r A F s t) (m : ∀ x, A x ↔ B x) (h : ∀ a x, F a x ↔ G a x)
    (l : s=u) (k : t=v) : Arc r B G u v := by
  have g : A=B := funext fun x => propext (m x)
  have e : F=G := funext fun a => funext fun x => propext (h a x)
  rw [←g,←e,←l,←k]
  exact p

theorem Arc.glue (p : Arc r A F s t) (q : Arc r B G u v) (j : link r t u)
    (m : split A B) (k : free F G) : Arc r (either A B) (extend F G) s v := by
  obtain ⟨T,h⟩ := p
  obtain ⟨Q,g⟩ := q
  have d : T.Apart Q := by
    intro z a b
    cases z with
    | base x => exact m x ((h.bases x).1 a) ((g.bases x).1 b)
    | via x => exact m x ((h.joins x).1 a).1 ((g.joins x).1 b).1
    | port i x => exact k i x ((h.sides _ _).1 a) ((g.sides _ _).1 b)
  refine ⟨T.cat Q d,⟨(Trace.cat_first d).trans h.src,(Trace.cat_last d).trans g.dst,
    ?_,?_,?_,?_⟩⟩
  · intro x; rw [Trace.cat_has,h.bases,g.bases]; rfl
  · intro x
    rw [Trace.cat_has,h.joins,g.joins,either]
    exact ⟨fun b => b.elim (fun a => ⟨.inl a.1,a.2⟩) (fun a => ⟨.inr a.1,a.2⟩),
      fun b => b.1.imp (fun a => ⟨a,b.2⟩) (fun a => ⟨a,b.2⟩)⟩
  · intro a x; rw [Trace.cat_has,h.sides,g.sides]; rfl
  intro x y e
  rcases (Trace.cat_step d).1 e with b|b|b
  · exact h.moves b
  · exact g.moves b
  rw [h.dst,g.src] at b
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact j
  exact j.symm

theorem portArc {x y : V} (r a : Int) (p : Peel.Rope A x y) :
    Arc r blanks (sector a A) (.port a x) (.port a y) := by
  obtain ⟨Q,start,last,mem,edge⟩ := p.ordered
  let T : Trace Node := {
    n := Q.n
    f := fun i => .port a (Q.f i)
    pos := Q.pos
    unique := fun _ _ i j e => Q.unique i j (Node.port.inj e).2
  }
  refine ⟨T,⟨congrArg (Node.port a) start,congrArg (Node.port a) last,?_,?_,?_,?_⟩⟩
  · intro p
    simp only [Trace.Has,T,reduceCtorEq,and_false,exists_const,blanks]
  · intro p
    simp only [Trace.Has,T,reduceCtorEq,and_false,exists_const,blanks,false_and]
  · intro b p
    rw [sector,←mem]
    constructor
    · rintro ⟨i,hi,e⟩
      obtain ⟨d,g⟩ := Node.port.inj e
      exact ⟨d.symm,i,hi,g⟩
    rintro ⟨rfl,i,h,rfl⟩
    exact ⟨i,h,rfl⟩
  rintro u v ⟨i,l,hi,hl,j,rfl,rfl⟩
  exact show a=a ∧ diag (Q.f i) (Q.f l) from ⟨rfl,edge ⟨i,l,hi,hl,j,rfl,rfl⟩⟩

end Thin.Gem
