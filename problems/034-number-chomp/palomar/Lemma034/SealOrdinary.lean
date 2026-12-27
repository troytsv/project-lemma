module

public import Lemma034.SealEnds

@[expose] public section

namespace Chomp.Screen
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {E W T G V U : Pool} {J d i j k u v x y z a b p q r s : Nat}
variable {P Y : Bool → Pool} {c : Nat → Int} {f idc : Nat → Nat}
variable {L H : Nat → Nat → Int}
namespace Guards
variable (w : Guards E T V L)
include w

theorem trace (l : Layout E W T J d) (t : hasEnd E T s i)
    (b : V p) (u : E x) (v : E y) (k : W (x+y)) (z : s=p+(x+y)) :
    ∃ r, hasEnd E T s r ∧ hits E p r := by
  obtain ⟨h,a,g,q⟩ := t
  obtain ⟨j,r,c,f,e⟩ := l.prescribed _ h
  have n : L p a≤0 := by
    apply Int.le_of_not_gt
    intro h'
    have := w.only _ _ b g h'
    have eq : i=x+y := by omega
    exact (l.sums _ _ u v).mp (eq ▸ h) k
  have := w.neutral p j r b c f (e ▸ h)
  have := w.self p b
  have := w.sum _ b _ _ _ _ _ _ c f g (w.rows p b) u v (by omega)
  exact w.identified b u v z (by omega)

theorem ordinary (l : Layout E W T J d) (t : Traces E T V H idc) (m : Markers E W G f)
    (sub : ∀ r, V r → G r) (a : E x) (b : W y) (k : f y=0) :
    missed G W (x+y) := by
  apply Classical.byContradiction
  intro all
  have v (p : Nat) (h : V p) : ∃ i j, E i ∧ E j ∧ W (i+j) ∧ x+y=p+(i+j) := by
    have j : hits W p (x+y) := Classical.byContradiction fun q => all ⟨p,sub p h,q⟩
    obtain ⟨r,g,e⟩ := j
    have := m.agree _ _ _ _ a b (w.rows _ h) g e
    obtain ⟨i,j,h',u,rfl⟩ := m.ordinary _ g (by omega)
    exact ⟨i,j,h',u,g,e⟩
  obtain ⟨r,h,j,u,e⟩ := m.ordinary _ b k
  obtain ⟨i,g⟩ := w.caught a j u (congrArg (x+·) e) v
  obtain ⟨p,x',s⟩ := w.escape l t g
  obtain ⟨j,k,q,o,k',e'⟩ := v _ x'
  obtain ⟨_,d',y'⟩ := w.trace l g x' q o k' e'
  exact s _ d' y'

theorem high (l : Layout E W T J d) (t : Traces E T V H idc) (m : Markers E W G f)
    (sub : ∀ r, V r → G r) (a : E x) (b : W y) : missed G W (x+y) := by
  by_cases k : f y=0
  · exact w.ordinary l t m sub a b k
  exact w.fresh m sub a b k

end Guards
end Chomp.Screen
