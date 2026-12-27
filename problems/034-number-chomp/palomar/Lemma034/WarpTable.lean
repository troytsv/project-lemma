module

public import Lemma034.WarpSize
public import Lemma034.Reed
public import Lemma034.Drum
public import Lemma034.Glow

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
variable {h' : Block} {ε : Bool}
def chips (K : Chain.Arena) (m : Nat) : Tester (output K m) :=
  Reed.tester (algorithm K) (Drum.register (Glow.switches K)) m

def tableOf (K : Chain.Arena) (m : Nat) : List Bool :=
  let r := chips K m
  (List.range (m+54*unitSize K.n K.m)).map fun t => !(r.bit t)

def decodeTable (a : List Bool) : Pool := fun i =>
  if h : i<a.length then a[i]=false else True

def instanceOf (K : Chain.Arena) : List Bool := tableOf K (80*unitSize K.n K.m)

theorem bit_read (K : Chain.Arena) (m x : Nat) : (chips K m).bit x=true ↔ output K m x :=
  (chips K m).sound x

theorem width_exact (K : Chain.Arena) (m : Nat) :
    (tableOf K m).length=m+54*stepSize K := by
  simp [tableOf,exactStep]

private theorem retrieve (r : Nat → Bool) (x n : Nat) :
    decodeTable ((List.range n).map (fun t => !(r t))) x ↔ x<n → r x=true := by
  by_cases e : x<n
  · have t : x<((List.range n).map (fun i => !(r i))).length := by simpa using e
    unfold decodeTable
    rw [dite_eq_left t, List.getElem_map,List.getElem_range]
    simp [e]
  simp [decodeTable,e]

theorem recovered (K : Chain.Arena) (m : Nat) (even : m%2=0) (wide : 80*stepSize K≤m) :
    decodeTable (tableOf K m)=output K m := by
  funext x
  apply propext
  unfold tableOf
  rw [retrieve,bit_read,← exactStep]
  constructor
  · intro c
    rcases Nat.lt_or_ge x (m+54*stepSize K) with g|g
    · exact c g
    exact (all_even K m even wide).2.2.2.1 _ g
  exact fun a _ => a

theorem readback (K : Chain.Arena) : decodeTable (instanceOf K)=reduction K := by
  unfold instanceOf reduction multiplicity
  rw [← exactStep]
  exact recovered K _ (by omega) (Nat.le_refl _)

theorem table_size (K : Chain.Arena) :
    (instanceOf K).length=134*unitSize K.n K.m ∧
    (instanceOf K).length≤134*polynomial K.n K.m := by
  have t := upper K
  unfold instanceOf
  rw [width_exact,← exactStep];omega

theorem table_winner (K : Chain.Arena) :
    (∃ x, 0<x ∧ decodeTable (instanceOf K) x ∧
      ∃ l, ∀ k, l≤k → ¬Actual.can (decodeTable (instanceOf K)) k [x]) ↔
      K.kayles K.n (fun i => i<K.n) := by
  rw [readback]
  exact unrestricted K
end Chomp.Loom
