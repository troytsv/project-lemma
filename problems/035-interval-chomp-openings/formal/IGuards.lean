import IReveal
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

open EvenCut

theorem lastStep (g : Zone a c r d m s) :
    Local a c off (hole d (a-1)) (2*a+s) (hole s (a-3)) (earlier a c) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  constructor
  · intro P f
    change Calm a c d s P at f
    constructor
    · rintro (e|⟨x,h,w⟩)
      · exact False.elim e
      obtain ⟨t,_,l,u,p⟩ := (f.menu g h).mp w
      exact ⟨t,l,u,(reveal g P u).mp p⟩
    rintro ⟨t,l,u,q⟩
    exact .inr ⟨a+(s+t),by omega,(f.test g l (by omega)).mpr ((reveal g P u).mpr q)⟩
  intro P f i h _
  exact .inr (Calm.strip g f h)

theorem guards (p : Size a c) : Guards a c := by
  have := p.wide; have := p.offset
  refine ⟨EvenG.noEarly p,?_⟩
  rw [show offset a c=2*a+(a+4-2*c) by unfold offset; omega]
  exact lastStep (zone p)

theorem reduceFinal (p : Size a c) :
    JournalSix.opening a c x ↔ ∃ t, x+5*c=15*a+3+t ∧
      goodAt a c (earlier a c) (freeGame a c) t := transfer p (guards p)

#print axioms guards
#print axioms reduceFinal
end
end Isle
