import CBoard
namespace Current

/- A second local check. Compare the candidate's exit predicate with
    a specified finite calculation, restricted to predecessor-closed
    inputs. No closed word may be discarded. -/
namespace Watch
structure Monitor where
  tick : Nat → Bool → Nat → Nat
  yes : Nat → Bool
structure Line where
  z : Nat
  s : Nat
  ban : Nat
  need : Nat
deriving DecidableEq

def fits (b n : Nat) (d : Role) (x : Bool) :=
  !d.site || if x then (b &&& d.next)==0 else d.prior==0 || !n.testBit d.prior

def forbid (b : Nat) (d : Role) (x : Bool) :=
  if d.site && !x && d.later != 0 then b ||| (2^d.later) else b
def needs (n : Nat) (d : Role) (x : Bool) :=
  if d.site && x then n ||| d.prev else n

def Line.next (g : Line) (M : Monitor) (op t : Nat) (d : Role) (x : Bool) : Line :=
  ⟨hop t x g.z, M.tick op x g.s,forbid g.ban d x,needs g.need d x⟩

structure Sheet where
  n : Nat
  table : Nat

def Sheet.atIx (p : Sheet) (i : Nat) : Line :=
  let v := (p.table >>> (64*i)) &&& 18446744073709551615
  ⟨read16 v 0, read16 v 1, read16 v 2, read16 v 3⟩

def cell (p : Sheet) (i : Nat) (t : Line) :=
  i<p.n && (let g:= p.atIx i; g.z==t.z && g.s==t.s && g.ban==t.ban && g.need==t.need)

def has (p : Sheet) (t : Line) := ∃ i, i<p.n ∧ p.atIx i=t

def trans (M : Monitor) (op t : Nat) (d : Role) (p l r : Sheet) (j : Nat) :=
  each (fun i=>
    let g := p.atIx i
    let k := j >>> (32*i)
    let work (x : Bool) := !fits g.ban g.need d x ||
      cell (if x then r else l) (read16 k x.toNat) (g.next M op t d x)
    work false && work true) p.n

def ending (M : Monitor) (p : Sheet) :=
  each (fun i => let g := p.atIx i; (g.z==1)==M.yes g.s) p.n

def Next (M : Monitor) (op t : Nat) (d : Role) (p l r : Sheet) :=
  ∀ g, has p g → ∀ x, fits g.ban g.need d x=true →
    has (if x then r else l) (g.next M op t d x)

variable {M : Monitor} {op t i j : Nat} {d : Role} {p l r : Sheet} {g : Line}
theorem cellOk (h : cell p i g=true) : has p g := by
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨i,h.1,?_⟩
  cases g; cases k : p.atIx i
  rw [k] at h
  simp only [Line.mk.injEq]
  exact ⟨h.2.1.1.1,h.2.1.1.2,h.2.1.2,h.2.2⟩

theorem checked (v : trans M op t d p l r j=true) : Next M op t d p l r := by
  rintro _ ⟨i,b,rfl⟩ x h
  have q := fromEach v b
  simp only [Bool.and_eq_true] at q
  cases x
  · have k := q.1
    simp only [h,Bool.not_true,Bool.false_or] at k
    exact cellOk k
  have k := q.2
  simp only [h,Bool.not_true,Bool.false_or] at k
  exact cellOk k

inductive Valid (M : Monitor) (code : Tile → Nat) : Sheet → List Tile → Prop where
| stop {p : Sheet} : ending M p=true → Valid M code p []
| step {p l r : Sheet} {u : Tile} {w : List Tile} : Next M (code u) u.t u.d p l r →
    (∀ b, offered u b → Valid M code (if b then r else l) w) → Valid M code p (u::w)

def scan (M : Monitor) (code : Tile → Nat) (f : Feed) : List Tile → Nat → Nat
  | [],v => v
  | u::w,v => scan M code f w (M.tick (code u) (f u) v)

end Watch

end Current
