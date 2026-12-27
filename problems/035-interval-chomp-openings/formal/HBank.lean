import HRing
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure Bank (a c d m : Nat) (P : Board) extends Shore a c d m P where
  odd : depth a m P (m-1)%2=1
  hole : ∀ j, a+2*m≤j → j<a+d+1 → ¬P j
  high : ∀ j, 2*a-m+2≤j → j<2*a → P j

theorem Bank.cap (g : FieldG a c r d m s) (f : Bank a c d m P) (x) (p : P x) : x<2*a := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rcases f.roof x p with h|h
  · exact h
  have v := f.row.2.2 x p (a+2*m) (.inr (.inr (by omega))) (by unfold D; omega)
  exact False.elim (f.hole _ (by omega) (by omega) v)

theorem Bank.stay (g : FieldG a c r d m s) (f : Bank a c d m P)
    (l : a+d+1≤x) (u : x<2*a-m+2) : Bank a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨f.toShore.stay g (by omega),?_,fun j l h p=>f.hole j l h p.1,
    fun j l h=>⟨f.high _ l h,by unfold D; omega⟩⟩
  unfold depth
  rw [popEq (Q:=P) (fun j _ h=>before (by omega))]
  exact f.odd

theorem Bank.noR (g : FieldG a c r d m s) (f : Bank a c d m P) (v : ring d m x) :
    ¬goodAt a c (clue a m) P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := v.1; have := v.2
  rw [f.toShore.rMove g v,depth,Gap.add _ (j:=a+2*m) (by omega) (by omega),
    pop0 (l:=a+2*m) (fun j l h=>f.hole j l (by omega)),Nat.add_zero]
  have t := f.odd
  unfold depth at t; rw [show a+m+1+(m-1)=a+2*m by omega] at t; omega

theorem Bank.noX (g : FieldG a c r d m s) (f : Bank a c d m P) (v : i<m) :
    ¬goodAt a c (clue a m) P i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [f.toShore.xMove g v]
  rintro ⟨l,h,w⟩
  rw [popfull (fun j b u=>f.high j (by omega) u)] at w; omega

theorem Bank.low (g : FieldG a c r d m s) (f : Bank a c d m P)
    (p : P x) (l : a+m+1≤x) (u : x<a+2*m) :
    goodAt a c (clue a m) (cut a c P x) (2*m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [(f.toShore.stay g (by omega)).rMove g ⟨by omega,by omega⟩,depth,
    show a+m+1+(2*m-(m+1))=a+2*m by omega]
  have t := f.odd
  unfold depth at t; rw [show a+m+1+(m-1)=a+2*m by omega] at t
  have q := popDrop (Q:=cut a c P x) l u p
    (fun y b h=>and_congr_right fun _=>by unfold D; omega)
  omega

theorem Bank.top (g : FieldG a c r d m s) (f : Bank a c d m P)
    (p : P x) (l : 2*a-m+2≤x) (u : x<2*a) :
    goodAt a c (clue a m) (cut a c P x) 2 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [(f.toShore.stay g (by omega)).xMove g (by omega)]
  have t := popDrop (Q:=cut a c P x) l u p
    (fun y b h=>and_congr_right fun _=>by unfold D; omega)
  rw [popfull (P:=P) f.high] at t
  omega

end
end EvenH
