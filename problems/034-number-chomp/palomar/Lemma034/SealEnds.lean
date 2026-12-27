module

public import Lemma034.SealChoice

@[expose] public section

namespace Chomp.Screen
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {E W T G V U : Pool} {J d i j k u v x y z a b p q r s : Nat}
variable {P Y : Bool → Pool} {c : Nat → Int} {f idc : Nat → Nat}
variable {L H : Nat → Nat → Int}
namespace Guards
variable (w : Guards E T V L)
include w

theorem escape (l : Layout E W T J d) (t : Traces E T V H idc) (a : hasEnd E T s i) :
    ∃ p, V p ∧ ∀ j, hasEnd E T s j → ¬hits E p j := by
  by_cases h : ∃ j, hasEnd E T s j ∧ idc i≠idc j
  · obtain ⟨j,b,k⟩ := h
    obtain ⟨p,v,y,z⟩ := t.mates l a b k
    obtain ⟨r,g,h₁,h₂⟩ := w.cover i j p a.1 b.1 v y z
    refine ⟨r,g,?_⟩
    intro m c o
    rcases t.two l a b k c with e|e
    · exact h₁ (t.uniform _ _ _ c.1 a.1 g e o)
    exact h₂ (t.uniform _ _ _ c.1 b.1 g e o)
  obtain ⟨p,v,z⟩ := w.miss_one l a.1
  refine ⟨p,v,?_⟩
  intro y b
  have e : idc i=idc y := Classical.byContradiction fun k => h ⟨y,b,k⟩
  exact fun h => z (t.uniform _ _ _ b.1 a.1 v e.symm h)

theorem identified (b : V p) (u : E x) (v : E y) (z : s=p+(x+y))
    (c : L p x+L p y<0) : ∃ i, hasEnd E T s i ∧ hits E p i := by
  by_cases e : L p x<0
  · exact ⟨p+x,⟨w.cancel _ _ b u e,y,v,by omega⟩,x,u,rfl⟩
  exact ⟨p+y,⟨w.cancel _ _ b v (by omega),x,u,by omega⟩,y,v,rfl⟩

theorem caught (u : E x) (v : E y) (z : E a) (s' : s=x+(y+a))
    (g : ∀ p, V p → ∃ k b, E k ∧ E b ∧ W (k+b) ∧ s=p+(k+b)) :
    ∃ i, hasEnd E T s i := by
  obtain ⟨p,b,l,h,r⟩ := w.avoid _ _ _ u v z
  obtain ⟨r',q,c,f,_,e⟩ := g _ b
  have := w.sum _ b _ _ _ _ _ _ u v z (w.rows _ b) c f (by omega)
  have := w.self _ b
  obtain ⟨i,t,_⟩ := w.identified b c f e (by omega)
  exact ⟨i,t⟩

end Guards
end Chomp.Screen
