/- Record exactly the marks visited. For the intervening squares
   it is enough to reserve a disjoint region for each part of the path. -/
module

public import Proof.Channels
public import Proof.Segments

@[expose] public section

namespace Thin.Cord
open Fold

abbrev Zone := Dot → Prop

def noneAt : Zone := fun _ => False
def spot (x : Dot) : Zone := fun p => p=x
def cup (A B : Zone) : Zone := fun p => A p ∨ B p
def Split (A B : Zone) := ∀ p, A p → B p → False
def empty : Wire := fun _ _ => False

structure Describes (r a : Int) (M E : Zone) (x y : Place) (T : Trace Place) : Prop where
  src : T.first=x
  dst : T.last=y
  marks : ∀ p, T.Has (.inl p) ↔ M p
  keys : ∀ ⦃q⦄, T.Has (.inr q) → E q
  valid : ∀ ⦃u v⦄, T.Step u v → Step (Leg r a) u v

def Strand (r a : Int) (M E : Zone) (x y : Place) (F : Wire := empty) :=
  ∃ T : Trace Place, Describes r a M E x y T ∧
    ∀ ⦃p q⦄, F p q → T.Step (.inl p) (.inr q)

abbrev Chain (r a : Int) (M E : Zone) (p q : Dot) :=
  Strand r a M E (.inl p) (.inl q)

variable {r a : Int} {M E N K : Zone} {x y z w : Place} {F G : Wire} {A B : Trace Place}
  {p q u v : Dot}

theorem Describes.disjoint (d : Describes r a M E x y A) (e : Describes r a N K z w B)
    (m : Split M N) (k : Split E K) : A.Apart B := by
  rintro (t|t) h j
  · exact m t ((d.marks _).1 h) ((e.marks _).1 j)
  exact k t (d.keys h) (e.keys j)

theorem follows {U V : Place} (e : Step (Leg r a) x y) (t : Ends x y U V) :
    Step (Leg r a) U V := by
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact Regular.symmetric _ e

namespace Strand

theorem change (d : Strand r a M E x y F) (m : ∀ p, M p ↔ N p) (k : ∀ q, E q → K q)
    (s : x = z) (t : y = w) : Strand r a N K z w F := by
  obtain ⟨T,h,g⟩ := d
  exact ⟨T,⟨h.src.trans s,h.dst.trans t,fun p => (h.marks p).trans (m p),
    fun q f => k q (h.keys f),h.valid⟩,g⟩

theorem trim (d : Strand r a M E x y F) (h : ∀ p q, G p q → F p q) :
    Strand r a M E x y G := by
  obtain ⟨T,t,g⟩ := d
  exact ⟨T,t,fun p q u => g (h p q u)⟩

theorem clear (d : Strand r a M E x y F) : Strand r a M E x y :=
  d.trim (fun _ _ h => False.elim h)

theorem mark (p : Dot) : Chain r a (spot p) noneAt p p := by
  refine ⟨Trace.one (.inl p),⟨rfl,rfl,?_,?_,?_⟩,fun _ _ h => False.elim h⟩
  · intro q; simp only [Trace.one_has,spot,Sum.inl.injEq]
  · intro q h; cases Trace.one_has.1 h
  exact fun _ _ h => False.elim (Trace.one_no_step h)

theorem key (q : Dot) : Strand r a noneAt (spot q) (.inr q) (.inr q) := by
  refine ⟨Trace.one (.inr q),⟨rfl,rfl,?_,?_,?_⟩,fun _ _ h => False.elim h⟩
  · intro p; simp only [Trace.one_has,noneAt,reduceCtorEq]
  · intro p h; exact Sum.inr.inj (Trace.one_has.1 h)
  exact fun _ _ h => False.elim (Trace.one_no_step h)

theorem glue (d : Strand r a M E x y) (e : Strand r a N K z w)
    (j : Step (Leg r a) y z) (m : Split M N) (k : Split E K) :
    Strand r a (cup M N) (cup E K) x w := by
  obtain ⟨T,t,_⟩ := d
  obtain ⟨U,b,_⟩ := e
  have h := t.disjoint b m k
  refine ⟨T.cat U h,⟨(Trace.cat_first h).trans t.src,(Trace.cat_last h).trans b.dst,
    ?_,?_,?_⟩,fun _ _ g => False.elim g⟩
  · intro p; rw [Trace.cat_has,t.marks,b.marks]; rfl
  · intro q f; exact ((Trace.cat_has h).1 f).imp (fun v => t.keys v) (fun v => b.keys v)
  intro i l f
  rcases (Trace.cat_step h).1 f with p|p|p
  · exact t.valid p
  · exact b.valid p
  rw [t.dst,b.src] at p
  exact follows j p

theorem extend (d : Strand r a M E x (.inl p)) (h : Leg r a p q) (k : ¬E q) :
    Strand r a M (cup E (spot q)) x (.inr q) := by
  apply (d.glue (key q) h (fun _ _ e => False.elim e) (by rintro u b (e : u=q); exact k (e ▸ b))).change
  · intro u; exact Iff.of_eq (or_false _)
  · exact fun _ t => t
  · rfl
  rfl

theorem beginKey (d : Strand r a M E (.inl p) y) (h : Leg r a p q) (k : ¬E q) :
    Strand r a M (cup E (spot q)) (.inr q) y := by
  apply ((key q).glue d h (fun _ e => False.elim e) (by rintro u (e : u=q) b; exact k (e ▸ b))).change
  · intro u; exact Iff.of_eq (false_or _)
  · exact fun _ t => Or.symm t
  · rfl
  rfl

theorem bridge (d : Strand r a M E x (.inl p)) (e : Strand r a N K (.inl u) y)
    (q : Dot) (h : Leg r a p q) (j : Leg r a u q) (m : Split M N) (k : Split E K)
    (c : ¬E q) (b : ¬K q) : Strand r a (cup M N) (cup (cup E (spot q)) K) x y := by
  apply (d.extend h c).glue e j m
  rintro t (g|f) l
  · exact k _ g l
  exact b ((show t=q from f) ▸ l)

end Strand
end Thin.Cord
