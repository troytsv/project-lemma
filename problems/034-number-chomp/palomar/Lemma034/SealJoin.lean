module

public import Lemma034.SealOrdinary

@[expose] public section

namespace Chomp.Screen
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {E W T G V U : Pool} {J d i j k u v x y z a b p q r s : Nat}
variable {P Y : Bool → Pool} {c : Nat → Int} {f idc : Nat → Nat}
variable {L H : Nat → Nat → Int}
structure Parts (E T G : Pool) (d : Nat) (P Y : Bool → Pool) : Prop where
  split : ∀ b i, Y b i → ¬Y (!b) i
  rows : ∀ b, ∃ p, P b p
  low : ∀ b p, P b p → E p
  miss : ∀ b p, P b p → ∀ i, T i → (¬hits E p i ↔ Y b i)
  edge : G d
  inside : ∀ p, G p → E p
  flush : ∀ p, G p → ∃ b, ∀ i, T i → Y b i → hits E p i

theorem Guards.finish (w : Guards E T V L) (l : Layout E W T J d)
    (t : Traces E T V H idc) (m : Markers E W G f)
    (sub : ∀ r, V r → G r) (u : Parts E T G d P Y) :
    Omission E W T G d P Y := by
  refine ⟨u.split,u.rows,u.low,u.miss,u.edge,u.inside,u.flush,?_,?_,?_⟩
  · obtain ⟨r,h,z,_⟩ := w.avoid _ _ _ l.max l.max l.max
    refine ⟨r,sub r h,?_⟩
    intro e
    subst r
    have := w.self _ h
    omega
  · intro i t'
    obtain ⟨r,b,h⟩ := w.low l l.max t'
    exact ⟨r,sub r b,fun a g e => h ⟨a,g,e⟩⟩
  intro i t'
  obtain ⟨r,b,h⟩ := w.high l t m sub l.max t'
  exact ⟨r,b,fun a g e => h ⟨a,g,e⟩⟩

end Chomp.Screen
