module

public import Lemma034.WarpTable

@[expose] public section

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

@[simp] theorem natVol (n : Nat) : vol n = n := rfl
@[simp] theorem boolVol (b : Bool) : vol b = 1 := rfl
@[simp] theorem pairVol (a : A) (b : B) : vol (a,b) = vol a + vol b := rfl
@[simp] theorem listVol (l : List A) : vol l = mass l := rfl

@[simp] theorem mass_nil : mass ([] : List A) = 0 := rfl
@[simp] theorem mass_cons (x : A) (l : List A) : mass (x::l) = 1 + vol x + mass l := rfl

theorem counted (l : List A) : l.length ≤ mass l := by
  induction l <;> simp only [mass_nil,mass_cons,List.length_nil, List.length_cons] <;> omega

theorem atMost {l : List A} {a : A} (h : a ∈ l) : vol a ≤ mass l := by
  induction l with
  | nil => cases h
  | cons u l ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := ih h
    omega

theorem listBound {l : List A} {n : Nat} (h : ∀ a ∈ l, vol a ≤ n) :
    mass l ≤ l.length * (1+n) := by
  induction l with
  | nil => simp [mass,listSize]
  | cons a l ih =>
    have := h a List.mem_cons_self
    have := ih fun y e => h y (List.mem_cons_of_mem a e)
    rw [mass_cons, List.length_cons,Nat.succ_mul]
    omega

inductive Polynomial : (Nat → Nat) → Prop
  | variableP : Polynomial (fun n => n)
  | constant (k : Nat) : Polynomial (fun _ => k)
  | add {p q} : Polynomial p → Polynomial q → Polynomial (fun n => p n + q n)
  | mul {p q} : Polynomial p → Polynomial q → Polynomial (fun n => p n * q n)

namespace Polynomial
variable {p q : Nat → Nat}
theorem mono (h : Polynomial p) {a b : Nat} (e : a ≤ b) : p a ≤ p b := by
  induction h with
  | variableP => exact e
  | constant _ => exact Nat.le_refl _
  | add _ _ u v => exact Nat.add_le_add u v
  | mul _ _ u v => exact Nat.mul_le_mul u v

theorem comp (h : Polynomial p) (g : Polynomial q) : Polynomial (fun n => p (q n)) := by
  induction h with
  | variableP => exact g
  | constant k => exact .constant k
  | add _ _ u v => exact .add u v
  | mul _ _ u v => exact .mul u v

theorem pow (h : Polynomial p) (j : Nat) : Polynomial (fun n => p n ^ j) := by
  induction j with
  | zero => simp only [Nat.pow_zero]; exact .constant 1
  | succ j ih => simp only [Nat.pow_succ]; exact .mul ih h
end Polynomial

def Small (f : X → Nat) := ∃ p, Polynomial p ∧ ∀ x, f x ≤ p (vol x)

namespace Small
variable {u v : X → Nat}
theorem input : Small (fun x : X => vol x) := ⟨_,.variableP,fun _ => Nat.le_refl _⟩
theorem fixed (n : Nat) : Small (fun _ : X => n) := ⟨_,.constant n,fun _ => Nat.le_refl _⟩
theorem add (h : Small u) (k : Small v) : Small (fun x => u x + v x) := by
  obtain ⟨_,p,i⟩ := h
  obtain ⟨_,q,j⟩ := k
  exact ⟨_,p.add q,fun x => Nat.add_le_add (i x) (j x)⟩
theorem mul (h : Small u) (k : Small v) : Small (fun x => u x * v x) := by
  obtain ⟨_,p,i⟩ := h
  obtain ⟨_,q,j⟩ := k
  exact ⟨_,p.mul q,fun x => Nat.mul_le_mul (i x) (j x)⟩
theorem below (h : Small u) (e : ∀ x, v x ≤ u x) : Small v := by
  obtain ⟨_,p,i⟩ := h
  exact ⟨_,p,fun x => Nat.le_trans (e x) (i x)⟩
theorem bind {y : X → A} {z : A → Nat} (h : Small z) (k : Small (fun x => vol (y x))) :
    Small (fun x => z (y x)) := by
  obtain ⟨_,p,i⟩ := h
  obtain ⟨_,q,j⟩ := k
  exact ⟨_,p.comp q,fun x => Nat.le_trans (i _) (p.mono (j x))⟩
theorem applyPoly {p : Nat → Nat} (h : Small u) (e : Polynomial p) :
    Small (fun x => p (u x)) := by
  obtain ⟨_,q,j⟩ := h
  exact ⟨_,e.comp q,fun x => e.mono (j x)⟩
end Small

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

def Fast (f : X → A) := ∃ t, Program f t ∧ Small (bill f t)

namespace Fast

variable {f : X → A} {g : X → B} {t : X → Nat}

theorem outputOf (h : Small (bill f t)) : Small (fun x => vol (f x)) := by
  apply h.below
  intro x
  unfold bill
  omega

theorem size (h : Fast f) : Small (fun x => vol (f x)) := by
  obtain ⟨_,_,a⟩ := h
  exact outputOf a

theorem pack (a : Program f t) (b : Small (fun x => vol (f x))) (c : Small t) : Fast f :=
  ⟨t,a,(((Small.fixed 1).add Small.input).add b).add c⟩

theorem atom (a : Atom f) (b : Small (fun x => vol (f x))) : Fast f :=
  pack (.atom a) b (.fixed 0)

theorem linear (a : Atom f) (b : ∀ x, vol (f x) ≤ vol x) : Fast f :=
  atom a (Small.input.below b)

theorem extra (a : Atom f) (k : Nat) (b : ∀ x, vol (f x) ≤ vol x+k) : Fast f :=
  atom a ((Small.input.add (Small.fixed k)).below b)

theorem comp {v : A → B} (a : Fast v) (b : Fast f) : Fast (fun x => v (f x)) := by
  obtain ⟨t,p,h⟩ := a
  obtain ⟨s,q,k⟩ := b
  have r := h.bind (y:=f) (outputOf k)
  exact pack (.seq q p) ((outputOf h).bind (y:=f) (outputOf k)) (k.add r)

theorem pair (a : Fast f) (b : Fast g) : Fast (fun x => (f x,g x)) := by
  obtain ⟨_,p,h⟩ := a
  obtain ⟨_,q,k⟩ := b
  exact pack (.pair p q) ((outputOf h).add (outputOf k)) (h.add k)

theorem id : Fast (fun x : X => x) := atom .ident Small.input

theorem fst {p : X → A × B} (a : Fast p) : Fast (fun x => (p x).1) :=
  (linear (.first (D:=A) (E:=B)) (fun _ => Nat.le_add_right _ _)).comp a
theorem snd {p : X → A × B} (a : Fast p) : Fast (fun x => (p x).2) :=
  (linear (.second (D:=A) (E:=B)) (fun _ => Nat.le_add_left _ _)).comp a
theorem up (a : Fast f) : Fast (fun p : X × B => f p.1) := a.comp id.fst

theorem const (k : A) : Fast (fun _ : X => k) := atom (.literal k) (.fixed (vol k))

omit [Volume A] in
private theorem sum_le {l : List A} {r : A → Nat} {d : Nat} (h : ∀ a ∈ l, r a ≤ d) :
    (l.map r).sum ≤ l.length*d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a List.mem_cons_self
    have := ih fun y e => h y (List.mem_cons_of_mem a e)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem walk {v : X × A → B} (a : Fast v) :
    Fast (fun p : X × List A => p.2.map (fun y => v (p.1,y))) := by
  obtain ⟨t,g,r,h,u⟩ := a
  have inner (p : X × List A) (y : A) (e : y ∈ p.2) :
      bill v t (p.1,y) ≤ r (vol p) :=
    Nat.le_trans (u _) (h.mono (Nat.add_le_add_left (atMost e) _))
  have copies : Small (fun p : X × List A => p.2.length) :=
    Small.input.below (fun p => Nat.le_trans (counted _) (Nat.le_add_left _ _))
  have unitCost : Small (fun p : X × List A => r (vol p)) := Small.input.applyPoly h
  apply pack (Program.walk g)
  · apply (copies.mul ((Small.fixed 1).add unitCost)).below
    intro p
    rw [listVol, ← List.length_map (f:=fun y => v (p.1,y)) (as:=p.2)]
    apply listBound
    intro y e
    obtain ⟨z,w,rfl⟩ := List.mem_map.mp e
    have := inner p z w
    unfold bill at this
    omega
  · exact (copies.mul unitCost).below fun p => sum_le (inner p)

theorem map {l : X → List A} (a : Fast l) {f : X → A → B}
    (b : Fast (fun p : X × A => f p.1 p.2)) :
    Fast (fun x => (l x).map (f x)) := b.walk.comp (id.pair a)

theorem loop {s : X → A} {step : X × Nat × A → A} (a : X → Nat → A)
    (hs : Fast s) (hf : Fast step) (start : ∀ x, a x 0 = s x)
    (next : ∀ x i, a x (i+1) = step (x,i,a x i))
    (space : Small (fun p : X × Nat => vol (a p.1 p.2))) :
    Fast (fun p : X × Nat => a p.1 p.2) := by
  obtain ⟨t,h,bs⟩ := hs
  obtain ⟨u,k,r,q,v⟩ := hf
  have body : Small (fun p : X × Nat => vol (p.1,p.2,a p.1 p.2)) := by
    apply (Small.input.add space).below
    intro p
    change vol p.1 + (p.2 + vol (a p.1 p.2)) ≤ (vol p.1 + p.2) + vol (a p.1 p.2)
    omega
  obtain ⟨z,w,l⟩ := (Small.applyPoly body q)
  apply pack (Program.loop a h k start next) space
  have left : Small (fun p : X × Nat => vol p.1) :=
    Small.input.below (fun _ => Nat.le_add_right _ _)
  have right : Small (fun p : X × Nat => p.2) :=
    Small.input.below (fun _ => Nat.le_add_left _ _)
  apply Small.add (bs.bind (y:=Prod.fst) left)
  apply (right.mul (Small.input.applyPoly w)).below
  intro p
  have lim (i : Nat) (e : i ∈ List.range p.2) :
      bill step u (p.1,i,a p.1 i) ≤ z (vol p) :=
    Nat.le_trans (v _) (Nat.le_trans (l (p.1,i))
      (w.mono (Nat.add_le_add_left (Nat.le_of_lt (List.mem_range.mp e)) _)))
  simpa only [List.length_range] using
    sum_le (l:=List.range p.2) (r:=fun i => bill step u (p.1,i,a p.1 i)) lim
end Fast
end Chomp.Loom.Cost
