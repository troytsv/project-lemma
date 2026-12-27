module

public import Proof.Harness

@[expose] public section

namespace Thin.Fold

/-- m paired indices and 2r+1-m unpaired columns. The high representative
    is i+2r+1. All unpaired marks have the low parity. -/
def Gnd (r m a : Int) (p : Dot) :=
  0≤p.1 ∧ p.1≤r ∧ 0≤p.2 ∧ p.2≤2*r ∧ (p.2<m ∨ (p.1+p.2)%2=a)

def col (r a : Int) (p : Dot) : Int :=
  if (p.1+p.2)%2=a then p.2 else p.2+2*r+1

def Key (r m : Int) (q : Dot) :=
  0≤q.1 ∧ q.1<r ∧ -r≤q.2 ∧ q.2≤r+m

/-- The key stores auxiliary column minus r. -/
def Leg (r a : Int) (p q : Dot) :=
  q.1≤p.1 ∧ p.1≤q.1+1 ∧
    (col r a p=q.2 ∨ col r a p+1=q.2 ∨ col r a p=q.2+2*r ∨ col r a p=q.2+2*r+1)

def Use (F : Wire) (q : Dot) := ∃ p, F p q

structure Span (r m a : Int) (F : Wire) : Prop where
  good : ∀ ⦃p q⦄, F p q → Gnd r m a p ∧ Key r m q ∧ Leg r a p q
  double : ∀ ⦃p q⦄, F p q → Tally (fun x => F x q) 2

def Apart (F G : Wire) := ∀ ⦃q⦄, Use F q → Use G q → False

def either (F G : Wire) : Wire := fun p q => F p q ∨ G p q

variable {r m a : Int} {F G H : Wire} {u v : Int}

theorem Apart.other (h : Apart F G) : Apart G F := fun _ b c => h c b

theorem Apart.join (fg : Apart F G) (fh : Apart F H) : Apart F (either G H) := by
  rintro q x ⟨p,b|b⟩
  · exact fg x ⟨p,b⟩
  exact fh x ⟨p,b⟩

theorem Span.join (f : Span r m a F) (g : Span r m a G) (h : Apart F G) :
    Span r m a (either F G) := by
  refine ⟨fun _ _ b => b.elim (fun t => f.good t) (fun t => g.good t),?_⟩
  rintro p q (e|e)
  · exact (f.double e).eqv (fun x => ⟨.inl,fun b => b.elim id (fun b => (h ⟨p,e⟩ ⟨x,b⟩).elim)⟩) rfl
  exact (g.double e).eqv (fun x => ⟨.inr,fun b => b.elim (fun b => (h ⟨x,b⟩ ⟨p,e⟩).elim) id⟩) rfl

theorem Span.assemble (h : Span r m a F) (pts : ∀ p, Gnd r m a p → Tally (F p) 2) :
    Regular (Gnd r m a) F := ⟨fun _ _ e => (h.good e).1,pts,fun _ _ e => h.double e⟩

theorem Apart.sum (h : Apart F G) {p : Dot} (f : Tally (F p) u) (g : Tally (G p) v) :
    Tally (either F G p) (u+v) := f.add g (fun _ b c => h ⟨p,b⟩ ⟨p,c⟩)

theorem Switch.add {x y : Dot} (s : Switch F G x y) (H : Wire) :
    Switch (either F H) (either G H) x y := by
  obtain ⟨b,d,t,f,g,k,l,c⟩ := s
  exact ⟨b,d,t,.inl f,.inl g,.inl k,.inl l,fun _ _ e v w => e.imp (fun z => c z v w) id⟩

theorem Holds.first {P : Dot → Prop} (h : Holds (either F G) P) : Holds F P :=
  fun _ _ _ k l => h (.inl k) (.inl l)

theorem Holds.last {P : Dot → Prop} (h : Holds (either F G) P) : Holds G P :=
  fun _ _ _ k l => h (.inr k) (.inr l)

end Thin.Fold
