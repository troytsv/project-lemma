module

public import Init

@[expose] public section

/- The graph and both games. The history records all moves, most recent first. -/

namespace Chomp.Numbers

abbrev Pool := Nat → Prop

def safe (A : Pool) (x : Nat) := A x ∧ x≠0

structure Numerical (S : Pool) (m : Nat) : Prop where
  zero : S 0
  add : ∀ {x y}, S x → S y → S (x+y)
  basic : safe S m
  least : ∀ {x}, safe S x → m ≤ x
  tail : ∃ c, ∀ z, c ≤ z → S z

end Chomp.Numbers

namespace Chomp.Actual

def available (S : Nat → Prop) (history : List Nat) (y : Nat) :=
  S y ∧ ∀ x ∈ history, x≤y → ¬S (y-x)

def can (S : Nat → Prop) : Nat → List Nat → Prop
  | 0, _ => False
  | n+1, h => ∃ y, 0<y ∧ available S h y ∧ ¬can S n (y::h)

def starts (S : Nat → Prop) (x : Nat) :=
  0<x ∧ S x ∧ ∃ n : Nat, ∀ k, n≤k → ¬can S k [x]

end Chomp.Actual

namespace Chomp.Chain

structure Arena where
  n : Nat
  m : Nat
  vertex : Nat → Bool → Nat
  bound : ∀ e, e<m → ∀ s, vertex e s<n
  simple : ∀ e, e<m → vertex e false ≠ vertex e true

inductive Coin where
  | play (i : Nat)
  | ask (h : Nat)
  | check (h : Nat) (s face : Bool)
  deriving DecidableEq

end Chomp.Chain

namespace Chomp.Chain.Arena

open Numbers

def adjacent (K : Arena) (i j : Nat) :=
  ∃ e,e<K.m ∧ ((i=K.vertex e false ∧ j=K.vertex e true) ∨
    (j=K.vertex e false ∧ i=K.vertex e true))

def closedOut (K : Arena) (A : Pool) (i : Nat) :=
  fun j => A j ∧ j≠i ∧ ¬ K.adjacent i j

/-- Literal Node Kayles. The next available set omits the closed neighborhood. -/
def kayles (K : Arena) : Nat → Pool → Prop
  | 0, _ => False
  | k+1, A => ∃ i,i<K.n ∧ A i ∧ ¬ K.kayles k (K.closedOut A i)

end Chomp.Chain.Arena

/- A true bit marks a gap. Indices begin at zero. Every index beyond the word belongs to the semigroup. -/

namespace Chomp.Loom

open Numbers

def decodeTable (a : List Bool) : Pool := fun i =>
  if h : i<a.length then a[i]=false else True

def cost (N : Nat) := (4*N+4)^52

namespace Yarn
def width (n : Nat) :=
  (n+1)*(n+1) + (1 - ((n+1)*(n+1))%2)
end Yarn

def height (n e : Nat) := n+10*e
def amount (n e : Nat) := Yarn.width (height n e)+10
def fuel (n e : Nat) := 100*(4*amount n e+height n e+17)
def unitSize (n e : Nat) := 50*(65536*(cost (fuel n e)+1))

def polynomial (n e : Nat) :=
  50*(65536*(cost (100*(4*((height n e+2)^2+10)+height n e+17))+1))

end Chomp.Loom

/- The program uses these record types as well as lists, pairs and natural numbers. -/

namespace Chomp.Loom

structure Block where
  b : Bool
  d : Nat
  i : Nat
  deriving DecidableEq
inductive Row where
  | act (i : Nat)
  | pad
  | port (j : Nat) (copy : Bool)
  | strip (u : Block) (s l : Bool)
  deriving DecidableEq
inductive Cell where
  | raw (r : Row)
  | comp (r : Row) (t : Nat)
  | dot (t : Nat)
  deriving DecidableEq

end Chomp.Loom

/- A first-order programming calculus. A natural number of magnitude n
   contributes n units of data. Each list cell contributes another unit.
   Every call charges for all input and output, as well as one operation. -/
namespace Chomp.Loom.Cost
open Chain

structure Input where
  vertices : Nat
  edges : List (Nat × Nat)
  valid : ∀ p ∈ edges, p.1 < vertices ∧ p.2 < vertices ∧ p.1 ≠ p.2

def Input.arena (a : Input) : Arena where
  n := a.vertices
  m := a.edges.length
  vertex i b := let p := a.edges[i]?.getD (0,0); if b then p.2 else p.1
  bound := by
    intro i hi b
    have h := a.valid _ (List.getElem_mem hi)
    cases b <;> simp only [List.getElem?_eq_getElem hi,Option.getD_some] <;>
      first | exact h.1 | exact h.2.1
  simple := by
    intro i hi
    have h := a.valid _ (List.getElem_mem hi)
    simpa [List.getElem?_eq_getElem hi] using h.2.2

def blockSize (h : Block) := 1+h.d+h.i
def coinSize : Coin → Nat
  | .play i | .ask i => i
  | .check i _ _ => i+2
def rowSize : Row → Nat
  | .act i => i
  | .pad => 0
  | .port j _ => j+1
  | .strip h _ _ => blockSize h+2
def cellSize : Cell → Nat
  | .raw r => rowSize r
  | .comp r t => rowSize r + t
  | .dot i => i
def listSize {D : Type} (s : D → Nat) : List D → Nat
  | [] => 0
  | a :: l => 1 + s a + listSize s l
def inputSize (a : Input) := a.vertices + listSize (fun p => p.1+p.2) a.edges

/- A closed grammar for data also rules out replacing a size function
   by a zero-cost encoding at a hidden intermediate type. -/
inductive Format : {D : Type} → (D → Nat) → Prop
  | n : Format (fun n : Nat => n)
  | b : Format (fun _ : Bool => 1)
  | unit : Format (fun _ : Unit => 0)
  | block : Format blockSize
  | coin : Format coinSize
  | row : Format rowSize
  | cell : Format cellSize
  | graph : Format inputSize
  | pair {D E : Type} {s : D → Nat} {t : E → Nat} :
      Format s → Format t → Format (fun p : D × E => s p.1 + t p.2)
  | list {D : Type} {s : D → Nat} : Format s → Format (listSize s)

class Volume (A : Type) where
  vol : A → Nat
  checked : Format vol
export Volume (vol)

instance : Volume Nat := ⟨_,.n⟩
instance : Volume Bool := ⟨_,.b⟩
instance : Volume Unit := ⟨_,.unit⟩
instance {A B : Type} [Volume A] [Volume B] : Volume (A × B) :=
  ⟨_,.pair Volume.checked Volume.checked⟩
abbrev mass {A : Type} [Volume A] := listSize (vol (A:=A))
instance {A : Type} [Volume A] : Volume (List A) := ⟨_,.list Volume.checked⟩
instance : Volume Input := ⟨_,.graph⟩
instance : Volume Block := ⟨_,.block⟩
instance : Volume Coin := ⟨_,.coin⟩
instance : Volume Row := ⟨_,.row⟩
instance : Volume Cell := ⟨_,.cell⟩

variable {X A B Y : Type} [Volume X] [Volume A] [Volume B] [Volume Y]

inductive Polynomial : (Nat → Nat) → Prop
  | variableP : Polynomial (fun n => n)
  | constant (k : Nat) : Polynomial (fun _ => k)
  | add {p q} : Polynomial p → Polynomial q → Polynomial (fun n => p n + q n)
  | mul {p q} : Polynomial p → Polynomial q → Polynomial (fun n => p n * q n)

def seeCoin : Coin → Nat × Nat × Bool × Bool
  | .play i => (0,i,false,false)
  | .ask i => (1,i,false,false)
  | .check i b c => (2,i,b,c)
def seeRow : Row → Nat × Nat × Bool × Block × Bool × Bool
  | .act i => (0,i,false,⟨false,0,0⟩,false,false)
  | .pad => (1,0,false,⟨false,0,0⟩,false,false)
  | .port j b => (2,j,b,⟨false,0,0⟩,false,false)
  | .strip h b c => (3,0,false,h,b,c)
def seeCell : Cell → Nat × Row × Nat
  | .raw r => (0,r,0)
  | .comp r i => (1,r,i)
  | .dot i => (2,.pad,i)

/- No primitive for applying an input function or testing a game. -/
inductive Atom : {D E : Type} → (D → E) → Prop
  | ident {D} : Atom (fun x : D => x)
  | first {D E} : Atom (fun x : D × E => x.1)
  | second {D E} : Atom (fun x : D × E => x.2)
  | literal {D E} (v : E) : Atom (fun _ : D => v)
  | plus : Atom (fun x : Nat × Nat => x.1 + x.2)
  | minus : Atom (fun x : Nat × Nat => x.1 - x.2)
  | times : Atom (fun x : Nat × Nat => x.1 * x.2)
  | quotient : Atom (fun x : Nat × Nat => x.1 / x.2)
  | rem : Atom (fun x : Nat × Nat => x.1 % x.2)
  | equal : Atom (fun x : Nat × Nat => decide (x.1 = x.2))
  | less : Atom (fun x : Nat × Nat => decide (x.1 < x.2))
  | atmost : Atom (fun x : Nat × Nat => decide (x.1 ≤ x.2))
  | test {D} : Atom (fun x : Bool × D × D => if x.1 then x.2.1 else x.2.2)
  | cons {D} : Atom (fun x : D × List D => x.1 :: x.2)
  | cat {D} : Atom (fun x : List D × List D => x.1 ++ x.2)
  | concat {D} : Atom (fun x : List (List D) => x.flatten)
  | len {D} : Atom (fun x : List D => x.length)
  | interval : Atom List.range
  | mem : Atom (fun x : Nat × List Nat => decide (x.1 ∈ x.2))
  | count : Atom (fun x : List Nat × Nat => x.1.count x.2)
  | sum : Atom (fun x : List Nat => x.sum)
  | get : Atom (fun x : List Nat × Nat => x.1[x.2]?.getD 0)
  | head : Atom (fun x : List Nat × Nat => x.1.headD x.2)
  | vertices : Atom (fun a : Input => a.vertices)
  | edges : Atom (fun a : Input => a.edges)
  | indexPair : Atom (fun x : List (Nat × Nat) × Nat => x.1[x.2]?.getD (0,0))
  | play : Atom Coin.play
  | ask : Atom Coin.ask
  | check : Atom (fun x : Nat × Bool × Bool => Coin.check x.1 x.2.1 x.2.2)
  | act : Atom Row.act
  | port : Atom (fun x : Nat × Bool => Row.port x.1 x.2)
  | strip : Atom (fun x : Block × Bool × Bool => Row.strip x.1 x.2.1 x.2.2)
  | raw : Atom Cell.raw
  | complement : Atom (fun x : Row × Nat => Cell.comp x.1 x.2)
  | dot : Atom Cell.dot
  | block : Atom (fun x : Bool × Nat × Nat => Block.mk x.1 x.2.1 x.2.2)
  | side : Atom Block.b
  | width : Atom Block.d
  | copy : Atom Block.i
  | coinFields : Atom seeCoin
  | rowFields : Atom seeRow
  | cellFields : Atom seeCell

def bill (f : X → A) (t : X → Nat) (x : X) := 1 + vol x + vol (f x) + t x

/- Index t records the sum of child bills. The outer bill adds the
   charge for the present call. The equations for the state trajectory
   uniquely determine the result and hence cannot supply advice. -/
inductive Program : {D E : Type} → [Volume D] → [Volume E] →
    (D → E) → (D → Nat) → Prop
  | atom {D E : Type} [Volume D] [Volume E] {f : D → E} :
      Atom f → Program f (fun _ => 0)
  | seq {D E F : Type} [Volume D] [Volume E] [Volume F]
      {f : D → E} {g : E → F} {u v} :
      Program f u → Program g v →
      Program (fun x => g (f x)) (fun x => bill f u x + bill g v (f x))
  | pair {D E F : Type} [Volume D] [Volume E] [Volume F]
      {f : D → E} {g : D → F} {u v} :
      Program f u → Program g v →
      Program (fun x => (f x,g x)) (fun x => bill f u x + bill g v x)
  | walk {D E F : Type} [Volume D] [Volume E] [Volume F]
      {f : D × E → F} {u} :
      Program f u →
      Program (fun p : D × List E => p.2.map (fun a => f (p.1,a)))
        (fun p => (p.2.map (fun a => bill f u (p.1,a))).sum)
  | loop {D E : Type} [Volume D] [Volume E] {s : D → E} {f : D × Nat × E → E}
      {u v} (a : D → Nat → E) :
      Program s u → Program f v → (∀ x, a x 0 = s x) →
      (∀ x i, a x (i+1) = f (x,i,a x i)) →
      Program (fun p : D × Nat => a p.1 p.2)
        (fun p => bill s u p.1 +
          ((List.range p.2).map (fun i => bill f v (p.1,i,a p.1 i))).sum)

end Chomp.Loom.Cost

/-- Number Chomp, Theorem 1. One encoder works at every even multiplicity
at least 80 J. Its canonical word has the displayed length bound and is
produced by a single program of polynomial total charge. -/
theorem Lemma034Comparator.reduction :
    ∃ E : Chomp.Chain.Arena → Nat → List Bool,
      let canonical := fun K : Chomp.Chain.Arena => E K (80 * Chomp.Loom.unitSize K.n K.m)
      (∀ (K : Chomp.Chain.Arena) (m : Nat), m % 2 = 0 → 80 * Chomp.Loom.unitSize K.n K.m ≤ m → (
        let w := E K m;
        let S := Chomp.Loom.decodeTable w;
        Chomp.Numbers.Numerical S m ∧ w.length = m + 54 * Chomp.Loom.unitSize K.n K.m ∧ m < w.length ∧
        w.length < 2*m ∧ ¬S (w.length-1) ∧ (∀ y, w.length ≤ y → S y) ∧ ((∃ x, Chomp.Actual.starts S x) ↔
        K.kayles K.n (fun i => i < K.n)) ∧ (Chomp.Actual.starts S m ↔ K.kayles K.n (fun i => i < K.n)))) ∧
      (∀ K : Chomp.Chain.Arena, (canonical K).length=134*Chomp.Loom.unitSize K.n K.m ∧
        (canonical K).length≤134*Chomp.Loom.polynomial K.n K.m) ∧
      (∃ t p, Chomp.Loom.Cost.Program (fun a : Chomp.Loom.Cost.Input => canonical a.arena) t
        ∧ Chomp.Loom.Cost.Polynomial p ∧ ∀ a : Chomp.Loom.Cost.Input, (
        let w := canonical a.arena;
        let S := Chomp.Loom.decodeTable w;
        let m := 80 * Chomp.Loom.unitSize a.vertices a.edges.length;
        Chomp.Loom.Cost.bill (fun g : Chomp.Loom.Cost.Input => canonical g.arena) t a ≤ p
        (a.vertices + a.edges.length) ∧ Chomp.Numbers.Numerical S m ∧ m % 2 = 0 ∧ m < w.length ∧
        w.length < 2*m ∧ ¬S (w.length-1) ∧ (∀ y, w.length ≤ y → S y) ∧ ((∃ x, Chomp.Actual.starts S x) ↔
        a.arena.kayles a.vertices (fun i => i < a.vertices)) ∧ (Chomp.Actual.starts S m ↔ a.arena.kayles
        a.vertices (fun i => i < a.vertices)))) := by
  sorry
