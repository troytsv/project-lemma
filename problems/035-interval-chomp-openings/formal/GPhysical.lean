import GA
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

abbrev reduced (a c d : Nat) (P : Board) := slide (8*a-2*c) (inner a d) P

theorem GFront (g : F a c r d m s)
    (f : Front a c (Physical.Board a c) (8*a-2*c+t) P) :
    Front a c (inner a d) t (reduced a c d P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact slideFront _ f (fun _ _=>fullAfter g.grid.region (by omega) _)

theorem moveG (g : F a c r d m s)
    (f : Front a c (Physical.Board a c) (8*a-2*c+t) P) (h : a≤t) :
    goodAt a c off P x ↔ ∃ j, x=8*a-2*c+j ∧ win a c d m (reduced a c d P) j := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have v : ∀ j, a≤j → inner a d j := fun _ _=>.inr (by omega)
  exact ((fromG g).gate v).moves (f.freeze v h) (shut (i:=m-1) (by omega) (by omega)
    ((GFront g f).2.1 _ (by omega) (.inl (by omega))))

theorem Bcount (_g : F a c r d m s) (P : Board) (l u : Nat) :
    bs a (reduced a c d P) l u=pop P (8*a-2*c+a+l) (8*a-2*c+a+u) := by
  rw [offsetPop]
  unfold bs T; apply popEq
  intro z _ _
  unfold reduced slide
  rw [and_iff_right (show inner a d (a+z) from .inr (by omega)),Nat.add_assoc]

theorem Ccount (_g : F a c r d m s) (P : Board) (l u : Nat) :
    cs a (reduced a c d P) l u=pop P (8*a-2*c+2*a+l) (8*a-2*c+2*a+u) := by
  rw [offsetPop]
  unfold cs C; apply popEq
  intro z _ _
  unfold reduced slide
  rw [and_iff_right (show inner a d (2*a+z) from .inr (by omega)),Nat.add_assoc]

end
end EvenG
