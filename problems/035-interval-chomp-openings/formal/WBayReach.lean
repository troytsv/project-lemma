import WBayCore
import WBoard
import CPins
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

def middle (d : Role) := decide (d=tagR)
def high (d : Role) := decide (d=tagY ∨ d=tagT ∨ d=tagE)

structure Token where
  x : Nat
  y : Nat
  on : Bool
  gone : Bool
  live : Bool
deriving DecidableEq

def Token.step (s : Token) (t : Nat) (d : Role) (b : Bool) : Token :=
  ⟨hop t b s.x,hop t (b && !high d && !(s.on && d.ahead 4)) s.y,s.on,
   s.gone || (!s.on && middle d && !b),s.live || (!s.on && high d && b)⟩

def Token.fire (s : Token) (t : Nat) : Token := ⟨hop t true s.x,hop t false s.y,true,false,false⟩

structure Gate where
  n : Nat
  data : Nat

def Gate.read (p : Gate) (i : Nat) : Token :=
  let v := p.data >>> (48*i)
  ⟨read16 v 0, read16 v 1, v.testBit 32,v.testBit 33,v.testBit 34⟩

def near (p : Gate) (i : Nat) (s : Token) :=
  if i<p.n then
    let v:=p.read i
    v.x==s.x && v.y==s.y && v.on==s.on && v.gone==s.gone && v.live==s.live
  else s.x==0 || (s.on && s.y==0)

def resident (p : Gate) (s : Token) :=
  s.x=0 ∨ (s.on=true ∧ s.y=0) ∨ ∃ i, i<p.n ∧ p.read i=s

theorem nearOk {p : Gate} {s : Token} (v : near p i s=true) : resident p s := by
  unfold near at v
  split at v
  · next h =>
      simp only [Bool.and_eq_true,beq_iff_eq] at v
      refine .inr (.inr ⟨_,h,?_⟩)
      cases s;cases e : p.read i
      rw [e] at v
      simp only [Token.mk.injEq]
      exact ⟨v.1.1.1.1,v.1.1.1.2,v.1.1.2,v.1.2,v.2⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at v
  exact v.imp_right Or.inl

def testGate (t : Nat) (d : Role) (p l r : Gate) (j h k : Nat) :=
  each (fun i=>
    let s:=p.read (i+h)
    let m:= j >>> (48*i)
    near l (read16 m 0) (s.step t d false) && near r (read16 m 1) (s.step t d true) &&
      (s.on || !middle d || near r (read16 m 2) (s.fire t))) (k-h)

def Span (t : Nat) (d : Role) (p l r : Gate) (h k : Nat) :=
  ∀ i, h≤i → i<k → let s:=p.read i
    (∀ b, resident (if b then r else l) (s.step t d b)) ∧
    (s.on=false → middle d=true → resident r (s.fire t))

theorem spanOk {d : Role} {p l r : Gate} (v : testGate t d p l r j h k=true) : Span t d p l r h k := by
  intro i u w
  have z := fromEach v (i:=i-h) (by omega)
  simp only [Nat.sub_add_cancel u,Bool.and_eq_true] at z
  refine ⟨?_,?_⟩
  · rintro (_|_)
    · exact nearOk z.1.1
    exact nearOk z.1.2
  intro a e
  have x:=z.2
  simp only [a,e,Bool.not_true,Bool.false_or] at x
  exact nearOk x

theorem extendSpan {d : Role} {p l r : Gate} (a : Span t d p l r i j) (b : Span t d p l r j k) :
    Span t d p l r i k := by
  intro h u v
  by_cases s : h<j
  · exact a _ u s
  exact b _ (by omega) v

def finishGate (p : Gate) :=
  each (fun i=>let s:=p.read i
    s.x != 1 || if s.on then s.y != 1 else !(s.gone && s.live)) p.n

inductive Bounds : Gate → List Tile → Prop
  | stop {p : Gate} : finishGate p=true → Bounds p []
  | next {p l r : Gate} {t : Tile} {w : List Tile} : clear t.t → Span t.t t.d p l r 0 p.n →
      (∀ b, offered t b → Bounds (if b then r else l) w) → Bounds p (t::w)

end
end Current.Wide.Bay

