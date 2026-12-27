import HFixC
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem Window.protect (g : FieldG a c r d m s) (f : Window a c r d m s i q P)
    (h : j<min i s) (l : 2≤j ∨ i≠m ∧ q=0) (p : C a P j) :
    Hwin a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.base; have := f.valid
  by_cases small : i=m
  · refine fixedBy g f.front p (x:=m+2) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [f.toPost.count (by omega),ite_eq_left (show i<m+2 by omega)]; omega
    rw [f.countC g (by omega) (by omega)]; omega
  have z : q=0 := by omega
  by_cases zero : j=0
  · subst j; have w := f.seen g
    exact fixAt0 g f.front w.start w.edge ((f.stock 1 (by omega)).mpr (by omega))
  by_cases last : j+1=i
  · refine fixedBy g f.front p (x:=i+2) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [f.toPost.count (by omega),ite_eq_left (show i<i+2 by omega)]; omega
    rw [f.countC g (by omega) (by omega)]; omega
  let b := min (i-i%2) s
  have bound : m+1≤b ∧ b≤s ∧ b≤i ∧ b%2=0 ∧ j<b := by unfold b; omega
  exact fixWhole g f.front (k:=b) (fun y u=>(f.atB y (by omega)).mpr (by omega))
    (fun y u=>(f.stock _ (by omega)).mpr (by omega)) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem Window.below (g : FieldG a c r d m s) (f : Window a c r d m s i q P)
    (w : goodAt a c (triple a) P x) : 2*a≤x := by
  have := f.floor; have := g.room
  by_cases h : x<a
  · exact False.elim (f.noA g ⟨x,h,w⟩)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  apply Nat.le_of_not_gt; intro t
  exact (f.toPost.nextB g (by omega) f.up (j:=j) (by omega) w.1).blocks w.2

theorem Window.noFirst (g : FieldG a c r d m s) (f : Window a c r d m s i 0 P) :
    Hwin a c (cut a c P (2*a+0)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have w := f.seen g
  exact fixAt0 g f.front w.start w.edge ((f.stock 1 (by omega)).mpr (by omega))

end
end EvenH
