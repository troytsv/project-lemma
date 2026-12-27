module

public import Lemma034.WarpNear

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
theorem tidy (h₀ : D.valid r₁) : D.useful (.base (bare r₁)) := by
  cases r₁ <;> exact ⟨h₀,rfl⟩

def up : Row → Nat
  | .strip h _ true => Repeat.width h.d
  | _ => 0

theorem rise (g : D.valid r₁) : up r₁≤18 ∧ (up r₁%2=0) := by
  cases r₁ with
  | strip h s l =>
    have a : h.d<5 := g.1
    cases l
    · exact ⟨Nat.zero_le _,rfl⟩
    change 10+2*h.d≤18 ∧ (10+2*h.d)%2=0
    omega
  | _ => exact ⟨Nat.zero_le _,rfl⟩

def zone (r : Row) : Nat := if r=last then 52 else 51

namespace Script
variable (S : Script D)

def raw (r : Row) := zone r*radix D+1024*S.val (.base (bare r))+up r
def mid (i : Nat) := 50*radix D+1024*S.val (.mid i)
def top (i : Nat) := S.mid i+S.mid i
def seed (h : Block) := 150*radix D+1024*S.val (.fresh h)
def atCell : Cell → Nat
  | .raw r => S.raw r
  | .comp r i => S.top i-S.raw r
  | .dot i => S.mid i

theorem size : 65536≤radix D := by unfold radix;omega
theorem even : radix D%2=0 := by unfold radix;omega

theorem rawBound (g : D.valid r₁) :
    51*radix D≤S.raw r₁ ∧ S.raw r₁<53*radix D ∧ S.raw r₁%2=0 := by
  have a := S.cap (tidy g)
  obtain ⟨b,t⟩ := rise g
  unfold raw zone
  split <;> unfold radix <;> omega

theorem midBound (g : i<D.length) :
    50*radix D≤S.mid i ∧ S.mid i<51*radix D ∧ S.mid i%2=0 := by
  have a := S.cap (k:=.mid i) g
  unfold mid radix
  omega

theorem seedBound (g : D.okay h) :
    150*radix D≤S.seed h ∧ S.seed h<151*radix D ∧ S.seed h%2=0 := by
  have a := S.cap (k:=.fresh h) g
  unfold seed radix
  omega

theorem topBound (g : i<D.length) :
    100*radix D≤S.top i ∧ S.top i<102*radix D ∧ S.top i%2=0 := by
  have := S.midBound g
  unfold top
  omega

theorem cellBound (g : D.good c) :
    47*radix D<S.atCell c ∧ S.atCell c<53*radix D ∧ S.atCell c%2=0 := by
  have := size (D:=D)
  cases c with
  | raw r =>
    have := S.rawBound (r₁:=r) g
    rw [atCell];omega
  | comp r i =>
    have := S.rawBound (r₁:=r) g.1
    have := S.topBound (i:=i) g.2.1
    rw [atCell];omega
  | dot i =>
    have := S.midBound (i:=i) g.1
    rw [atCell];omega

theorem lastBound (g : D.good c) : S.atCell c≤S.atCell (.raw last) := by
  have w : 52*radix D≤S.atCell (.raw last) := by
    rw [atCell,raw,zone,ite_eq_left rfl]
    omega
  cases c with
  | raw r =>
    by_cases e : r=last
    · rw [e];exact Nat.le_refl _
    have := S.cap (tidy (r₁:=r) g)
    have := rise (r₁:=r) g
    apply Nat.le_trans _ w
    rw [atCell,raw,zone,ite_eq_right e]
    unfold radix
    omega
  | comp r i =>
    apply Nat.le_trans _ w
    have := S.rawBound (r₁:=r) g.1
    have := S.topBound (i:=i) g.2.1
    rw [atCell];omega
  | dot i =>
    apply Nat.le_trans _ w
    have := S.midBound (i:=i) g.1
    rw [atCell];omega

end Script
end Chomp.Loom
