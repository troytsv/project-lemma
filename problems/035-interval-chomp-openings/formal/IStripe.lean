import IRed
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def stripe (a r : Nat) (P : Board) := ∀ j, r≤j → j<a → T a P j
def short (a : Nat) (P : Board) (i : Nat) :=
  (i%2=1 ∧ bs a P 0 i%2=0 ∧ cs a P 0 i%2=0) ∨
  (i%2=0 ∧ bs a P 0 i%2=1 ∧ cs a P 0 i%2=1 ∧ P (2*a))

theorem Ready.firstCount (g : Shape a c r d m) (h : i<m) (P : Board) :
    left a (cut a c P i) i=bs a P 0 i ∧ cs a (cut a c P i) 0 i=cs a P 0 i ∧
    Layers.right a r (cut a c P i) i=bs a P (r+i) a := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  refine ⟨popEq ?_,popEq ?_,popEq ?_⟩ <;> intro j u v <;>
    exact and_iff_left (by unfold D; omega)

theorem Ready.odd (g : Shape a c r d m) (f : Ready a c d P) (q : stripe a r P)
    (l : 1≤i) (h : i<m) (v : i%2=1) :
    win a c P i ↔ bs a P 0 i%2=0 ∧ cs a P 0 i%2=0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have b := shortPocket g f l (by omega)
  have e := Ready.firstCount g h P
  have t : bs a P (r+i) a=a-(r+i) := popfull (fun _ w y=>q _ (by omega) y)
  refine ⟨fun z=>?_,fun z=>⟨(f.first g (by omega)).1,b.evenLoss g (by unfold fullBand; omega)⟩⟩
  apply Classical.byContradiction; intro u
  exact b.fail g (by unfold recoverable; omega) z.2

theorem Ready.shortMove (g : Shape a c r d m) (f : Ready a c d P) (q : stripe a r P)
    (p : P a) (l : 1≤i) (h : i<m) :
    win a c P i ↔ short a P i := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  by_cases w : i%2=1
  · rw [f.odd g q l h w,short,and_iff_right w,or_iff_left (by intro v; have := v.1; omega)]
  have b := shortPocket g f l (by omega)
  have e := Ready.firstCount g h P
  have t : bs a P (r+i) a=a-(r+i) := popfull (fun _ w y=>q _ (by omega) y)
  have k : P (2*a-1) := by
    have v := q (a-1) (by omega) (by omega)
    unfold T at v; rwa [show a+(a-1)=2*a-1 by omega] at v
  have z : cut a c P i (2*a) ↔ P (2*a) := and_iff_left (by unfold D; omega)
  rw [win,goodAt,and_iff_right (f.first g (by omega)).1]
  change lose a c (cut a c P i) ↔ _
  rw [b.oddLoss g (by omega) ⟨p,by unfold D; omega⟩ ⟨k,by unfold D; omega⟩ (by omega),
    e.1,e.2.1,z,short,or_iff_right (fun v=>w v.1),and_iff_right (show i%2=0 by omega)]

end
end Isle
