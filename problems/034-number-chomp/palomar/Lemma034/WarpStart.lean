module

public import Lemma034.LoomMap

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
structure Script (D : Grid Z) where
  num : Numbering D
  values : Names D.slots

namespace Script
variable (S : Script D)
def val (k : Key) := S.values.val (S.num.code k)

theorem cap {k : Key} (h : D.useful k) : S.val k<cost D.slots :=
  S.values.cap _ (S.num.cap _ h)

theorem inc {k l : Key} (u : S.num.code k<S.num.code l) (w : D.useful l) :
    S.val k<S.val l := S.values.strict _ _ u (S.num.cap _ w)

theorem free {a b : List Key} (la : a.length≤24) (lb : b.length≤24)
    (ha : ∀ k ∈ a, D.useful k) (hb : ∀ k ∈ b, D.useful k)
    (e : (a.map S.val).sum=(b.map S.val).sum)
    (h : Key → Int) : (a.map h).sum=(b.map h).sum := by
  classical
  let u (i : Nat) := ∃ k, D.useful k ∧ S.num.code k=i
  let g (i : Nat) := if a : u i then h (Classical.choose a) else 0
  have good (k : Key) (w : D.useful k) : g (S.num.code k)=h k := by
    have c : u (S.num.code k) := ⟨k,w,rfl⟩
    have d := Classical.choose_spec c
    simp only [g,dite_eq_left c,S.num.unique _ _ d.1 w d.2]
  have step (v : List Key) (w : ∀ k ∈ v, D.useful k) :
      (v.map S.num.code).map g=v.map h := by
    rw [List.map_map]
    exact List.map_congr_left (fun k t => good k (w k t))
  have small (v : List Key) (w : ∀ k ∈ v, D.useful k) :
      ∀ i ∈ v.map S.num.code, i<D.slots := by
    intro i t
    obtain ⟨k,p,rfl⟩ := List.mem_map.mp t
    exact S.num.cap _ (w k p)
  rw [← step _ ha,← step _ hb]
  exact S.values.free _ _ (by simpa using la) (by simpa using lb) (small a ha) (small b hb)
    (by rw [List.map_map,List.map_map];exact e) g

theorem sumCap {v : List Key} (w : ∀ k ∈ v, D.useful k) :
    (v.map S.val).sum≤v.length*cost D.slots := by
  induction v with
  | nil => simp
  | cons k v ih =>
    have := ih (fun i t => w i (List.mem_cons_of_mem _ t))
    have := S.cap (w k (List.mem_cons_self ..))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega
end Script

def radix (D : Grid Z) := 65536*(cost D.slots+1)
def scale (D : Grid Z) := 50*radix D

abbrev Lamp := Key → Int

def Spells (S : Script D) (x n : Nat) (h : Lamp) (v : Int) : Prop :=
  ∃ (a b : List Key) (g d : Int),
    (∀ k ∈ a, D.useful k) ∧ (∀ k ∈ b, D.useful k) ∧
    a.length+b.length≤n ∧ -(18*(n : Int))≤d ∧ d≤18*(n : Int) ∧
    (x:Int)=g*radix D+1024*((a.map S.val).sum-(b.map S.val).sum:Int)+d ∧
    v=(a.map h).sum-(b.map h).sum
end Chomp.Loom
