module

public import Window
public import BoardSpec

@[expose] public section

/- Compare the data-bearing predicates used by the reusable lemmas with
   the claimed vertex and edge sets, including cyclic wrap. -/
namespace Incidence
open Thin

variable {V : Type}

def visit (A : Trace V) (x : V) := ∃ i, i < A.n ∧ A.f i = x
def side (A : Trace V) (u v : V) := ∃ i j, i<A.n ∧ j<A.n ∧
  ((i+1=j ∨ j+1=i) ∨ (i=0 ∧ j+1=A.n) ∨ (j=0 ∧ i+1=A.n)) ∧ A.f i=u ∧ A.f j=v
def isEdge (a b u v : V) := (u=a ∧ v=b) ∨ (u=b ∧ v=a)

def switched (A B C : Trace V) (a b c d : V) :=
  C.n=A.n+B.n ∧
  (∀ u, visit C u ↔ visit A u ∨ visit B u) ∧
  ∀ u v, side C u v ↔
    (side A u v ∧ ¬isEdge a b u v) ∨ (side B u v ∧ ¬isEdge c d u v) ∨
    isEdge b c u v ∨ isEdge a d u v

def reconnected (A B C : Trace V) (a e b c f d g h : V) :=
  C.n=A.n+B.n ∧
  (∀ u, visit C u ↔ ((visit A u ∧ u≠e) ∨ u=h) ∨ ((visit B u ∧ u≠f) ∨ u=g)) ∧
  ∀ u v, side C u v ↔
    ((side A u v ∧ u≠e ∧ v≠e) ∨ isEdge b h u v) ∨
    ((side B u v ∧ u≠f ∧ v≠f) ∨ isEdge c g u v) ∨
    isEdge h d u v ∨ isEdge a g u v

theorem switch_iff (A B C : Trace V) (a b c d : V) :
    Trace.Swap A B C a b c d ↔ switched A B C a b c d :=
  ⟨fun s => ⟨s.size,s.mem,s.edges⟩,fun s => ⟨s.1,s.2.1,s.2.2⟩⟩

theorem weave_iff (A B C : Trace V) (a e b c f d g h : V) :
    Trace.Weave A B C a e b c f d g h ↔ reconnected A B C a e b c f d g h :=
  ⟨fun s => ⟨s.size,s.mem,s.edges⟩,fun s => ⟨s.1,s.2.1,s.2.2⟩⟩

open ExternalSpec

def contactMark (r a k x : ℕ) : Square := (r+(k+(a+k+x)%2),x)
def outside (r a k x : ℕ) : Square := (if (k+x+r+a+1)%2=0 then k else k+2*r+1,x)
def inside (r n : ℕ) (v : Square) := v.1<3*r+1 ∧ v.2<n
def leap (r : ℕ) (x y : Square) :=
  (gap x.1 y.1 r ∧ gap x.2 y.2 (r+1)) ∨ (gap x.1 y.1 (r+1) ∧ gap x.2 y.2 r)

def boardTile (r a k : ℕ) (C : Trace Square) :=
  C.n=(r+1)*(4*r+2) ∧
  (∀ ⦃u⦄, visit C u → inside r (4*r+2) u) ∧
  (∀ ⦃u⦄, visit C u → group r u=a) ∧
  (∀ u, inside r (4*r+2) u → marked r u → group r u=a → visit C u) ∧
  (∀ ⦃u v⦄, side C u v → leap r u v) ∧
  side C (contactMark r a k 0) (outside r a k r) ∧
  side C (contactMark r a k (4*r+1)) (outside r a k (3*r+1))

theorem panel_iff (r a k : ℕ) (C : Trace Square) : Panel r a k C ↔ boardTile r a k C := by
  constructor
  · exact fun p => ⟨p.size,p.inside,p.same,p.full,p.jump,p.left,p.right⟩
  rintro ⟨n,i,s,f,j,l,h⟩
  exact ⟨n,i,s,f,j,l,h⟩

end Incidence
