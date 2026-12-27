import HBank
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem Bank.only (g : FieldG a c r d m s) (f : Bank a c d m P)
    (w : goodAt a c (clue a m) P x) : a+d+1≤x ∧ x<2*a-m+2 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have none := (recursion.mp w.2).2
  have v := f.cap g x w.1
  rcases f.row.1 x w.1 with h|h|h
  · exact False.elim (f.noX g h w)
  · exact False.elim (f.noR g h w)
  by_cases l : x<a+(m+1)
  · have t := f.toCrown.forbidden g w h l
    exact False.elim (f.gone (t ▸ w.1))
  by_cases u : x<a+2*m
  · exact False.elim (none ⟨_,f.low g w.1 (by omega) u⟩)
  by_cases q : x<2*a-m+2
  · exact ⟨Nat.le_of_not_gt (fun z=>f.hole _ (by omega) z w.1),q⟩
  exact False.elim (none ⟨_,f.top g w.1 (by omega) v⟩)

theorem bankLoss (g : FieldG a c r d m s) (f : Bank a c d m P) :
    Loss a c (clue a m) P ↔ pop P (a+d+1) (2*a-m+2)%2=0 :=
  oneRow (I:=Bank a c d m) f ⟨_,f.cap g⟩ (by have := g.room; have := g.big; have := g.step; omega)
    (fun _ v=>v.toCrown.quiet g) (fun _ v _ p=>v.only g p)
    (fun _ v _ l u _=>v.stay g l u)

theorem Shore.required (g : FieldG a c r d m s) (f : Shore a c d m P)
    (h : ∀ j, 2*a-m+3≤j → j<2*a → P j) (w : Loss a c (clue a m) P) :
    Bank a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have no := (recursion.mp w).2
  have odd (y) (l : a+2*m≤y) (u : y≤a+d+1) : pop P (a+m+1) y%2=1 := by
    have v : ring d m (y-a) := ⟨by omega,by omega⟩
    have e : ¬goodAt a c (clue a m) P (y-a) := fun t=>no ⟨_,t⟩
    rw [f.rMove g v,depth,show a+m+1+(y-a-(m+1))=y by omega] at e; omega
  refine ⟨f,?_,?_,?_⟩
  · unfold depth; exact odd _ (by omega) (by omega)
  · intro j l u p
    have y := odd j l (by omega)
    have t := odd (j+1) (by omega) (by omega)
    rw [pop,bit1 p,ite_eq_left (by omega)] at t; omega
  intro j l u
  by_cases v : 2*a-m+3≤j
  · exact h j v u
  apply Classical.byContradiction; intro n
  apply no; refine ⟨2,(f.xMove g (by omega : 2<m)).mpr ⟨by omega,by omega,?_⟩⟩
  rw [Gap.add _ (j:=2*a-m+3) (by omega) (by omega),popfull h,
    pop0 (by intro y a1 b1; rw [show y=j by omega]; exact n)]
  omega

#print axioms bankLoss

end
end EvenH
