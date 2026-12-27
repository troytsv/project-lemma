import TwentyHIsland
namespace Twenty
open _root_.EvenH
-- PivotG
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem fromC (g : FieldG a c r d m s) :
    Local a c off (Physical.Board a c) (7*a-3*c) (line a d m) (clue a m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have h := (localFirst g.toFrame).link (fun _ h=>.inr (by omega))
    (fun _ _=>fullAfter g.grid.region (by omega) _) (by show a≤2*a+s; omega) (gateC g)
  rwa [show 4*a-c+(2*a+s)=7*a-3*c by omega] at h

theorem fromG (g : FieldG a c r d m s) :
    Local a c off (Physical.Board a c) (8*a-2*c) (inner a d) (bell d m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have h := (fromC g).link (fun _ _=>.inr (.inr (by omega)))
    (fun _ _=>fullAfter g.grid.region (by omega) _) (by show a≤a+m+1; omega) (gateG g)
  rwa [show 7*a-3*c+(a+m+1)=8*a-2*c by omega] at h

theorem beforeG (g : FieldG a c r d m s)
    (f : Frozen a c (Physical.Board a c) (8*a-2*c) (inner a d) P)
    (l : x<8*a-2*c) :
    goodAt a c off P x ↔ x=8*a-3*c ∧ bell d m (slide (8*a-2*c) (inner a d) P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have b : 7*a-3*c+(a+m+1)=8*a-2*c := by omega
  rw [← b] at f
  have z : FullZ a c d m (slide (7*a-3*c) (line a d m) P) :=
    f.next (fun _ _=>fullAfter g.grid.region (by omega) _)
  have eq := pivotWin g z
  unfold shiftZ at eq
  rw [slide_slide P _ (fun _=>show line a d m _ from .inr (.inr (by omega))),b] at eq
  have h := (fromC g).gate (fun _ _=>.inr (.inr (by omega)))
  rw [h.moves (f.1.freeze (fun _ _=>.inr (.inr (by omega))) (by omega))
    ((z.head g).quiet g),← eq]
  constructor
  · rintro ⟨i,e,w⟩
    rcases z.1.1 _ w.1 with v|v|v
    · exact False.elim (z.noX g v w)
    · exact False.elim (z.noR g v w)
    have := (z.head g).forbidden g w v (by omega)
    subst i; exact ⟨by omega,w⟩
  rintro ⟨e,w⟩; exact ⟨a,by omega,w⟩

#print axioms fromG
#print axioms beforeG

end
end EvenH

end Twenty
