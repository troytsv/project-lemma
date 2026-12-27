module

public import Lemma034.WarpSwitch

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
variable {h' : Block} {ε : Bool}
def twin (h : Block) : Row → Row
  | .strip v s l => .strip v (if v=h then !s else s) l
  | r => r

def flip (h : Block) : Cell → Cell
  | .raw r => .raw (twin h r)
  | .comp r i => .comp (twin h r) i
  | .dot i => .dot i

theorem swap_good (h : Block) (e : D.good c) : D.good (flip h c) := by
  cases c with
  | dot => exact e
  | raw r | comp r i => cases r <;> exact e

theorem twice (h : Block) (c : Cell) : flip h (flip h c)=c := by
  cases c with
  | dot => rfl
  | raw r | comp r i =>
    cases r <;> simp [flip,twin]
    all_goals split <;> simp_all

namespace Script
def Hop (S : Script D) (h : Block) (x y : Nat) :=
  (y:Int)=x+S.read (S.slide h) x ∧ (x:Int)=y+S.read (S.slide h) y

theorem Hop.moves (p : S.Hop h x y) : S.turn h x=y ∧ S.turn h y=x := by
  unfold Hop at p
  unfold turn
  omega

variable (S : Script D)
theorem stepRaw (h : Block) (r : Row) :
    (S.raw (twin h r):Int)=S.raw r+S.slide h (.base (bare r)) := by
  cases r with
  | strip v s l =>
    by_cases e : v=h
    · subst v
      have z : ∀ b t, zone (.strip h b t)=51 := by intro b t;simp [zone,last]
      cases l <;> simp [twin,slide,point,raw,bare,z,up] <;> omega
    simp [twin,bare,slide,e]
  | _ => simp [twin,slide,bare]

theorem stepCell (h : Block) (q : D.good c) :
    (S.atCell (flip h c):Int)=S.atCell c+S.read (S.slide h) (S.atCell c) := by
  rw [S.cellRead q]
  cases c with
  | raw r => exact S.stepRaw h r
  | dot i => simp [flip,score,slide]
  | comp r i =>
    have t := S.stepRaw h r
    have w := (swap_good h q)
    have := S.rawBound (r₁:=twin h r) w.1
    have := S.rawBound (r₁:=r) q.1
    have := S.topBound (i:=i) q.2.1
    simp only [flip,atCell,score,show S.slide h (.mid i)=0 from rfl]
    omega

theorem switchCell (h : Block) (q : D.good c) :
    S.Hop h (S.atCell c) (S.atCell (flip h c)) := by
  refine ⟨S.stepCell h q,?_⟩
  have t := S.stepCell h (swap_good h q)
  rwa [twice] at t

theorem switchRow {S : Script D} (h : Block) (e : S.E x) :
    ∃ y, S.E y ∧ S.Hop h x y := by
  obtain ⟨c,u,rfl⟩ := e
  exact ⟨_,⟨_,swap_good h u,rfl⟩,S.switchCell h u⟩

theorem switchLow {S : Script D} (h : Block) (e : S.A x) :
    ∃ y, S.A y ∧ S.Hop h x y := by
  obtain ⟨x,e,rfl⟩ := e
  obtain ⟨y,v,m⟩ := switchRow h e
  refine ⟨_,⟨y,v,rfl⟩,?_⟩
  unfold Hop at m ⊢
  rw [lowRead e,lowRead v];omega
end Script
end Chomp.Loom
