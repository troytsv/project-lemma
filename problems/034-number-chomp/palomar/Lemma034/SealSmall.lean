module

public import Lemma034.SealCore

@[expose] public section

namespace Chomp.Screen
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {E W T G V U : Pool} {J d i j k u v x y z a b p q r s : Nat}
variable {P Y : Bool → Pool} {c : Nat → Int} {f : Nat → Nat}
variable {L H : Nat → Nat → Int}
namespace Guards
variable (w : Guards E T V L)
include w

theorem miss_one (u : Layout E W T J d) (t : T i) : missed V E i := by
  obtain ⟨a,b,v,k,rfl⟩ := u.prescribed _ t
  obtain ⟨p,j,o,_⟩ := w.cover _ _ _ t t v ⟨b,k,rfl⟩ ⟨b,k,rfl⟩
  exact ⟨_,j,o⟩

theorem low (u : Layout E W T J d) (a : E x) (b : E y) : missed V E (x+y) := by
  obtain ⟨p,z,ea,eb,_⟩ := w.avoid x y y a b b
  by_cases h : hits E p (x+y)
  · obtain ⟨r,v,e⟩ := h
    have := (w.sum _ z).two a b (w.rows _ z) v e
    have := w.self _ z
    rw [e]
    exact w.miss_one u (w.cancel p r z v (by omega))
  exact ⟨p,z,h⟩

theorem fresh (m : Markers E W G f) (sub : ∀ r, V r → G r) (a : E x) (b : W y)
    (k : f y≠0) : missed G W (x+y) := by
  obtain ⟨t,z,l⟩ := m.fresh y b k
  obtain ⟨p,c,rx,rt,_⟩ := w.avoid _ _ _ a z z
  by_cases h : hits W p (x+y)
  · obtain ⟨r,v,e⟩ := h
    have same := m.agree _ _ _ _ a b (w.rows p c) v e
    obtain ⟨s,o,q⟩ := m.fresh r v (by omega)
    have := (w.sum _ c).two a o (w.rows p c) z (by omega)
    have := w.self p c
    have := w.only p s c o (by omega)
    rw [show x+y=f y by omega]
    exact m.gone _ b k
  exact ⟨p,sub p c,h⟩

end Guards
end Chomp.Screen
