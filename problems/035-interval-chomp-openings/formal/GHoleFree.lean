import GHoleCheck
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Stock.hit (g : F a c r d m s) (k : Stock a c d m P)
    (l : d+2≤m+i) (u : i<r) (v : i%2=1 ∨ d<i) :
    Hole a c r d m i (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨k.post g (by omega) u,l,u,v,?_⟩
  intro j h e
  exact ⟨k.stock _ (by omega) e,by unfold D; omega⟩

theorem baseWin.blocks (z : baseWin a c d m P) : ¬lost a c d m P := by
  obtain ⟨x,_,p⟩ := z; exact fun h=>(recursion.mp h).2 ⟨_,p⟩

theorem Hole.free (g : F a c r d m s) (f : Hole a c r d m i P)
    (p : win a c d m P x) :
    (x=2*a ∧ d≠2*m) ∨ 2*a+min i d≤x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  by_cases h : x<a
  · exact False.elim (f.noA g ⟨_,h,p⟩)
  by_cases k : x<2*a
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    exact False.elim ((f.next g (by omega) p.1).blocks p.2)
  by_cases u : 2*a+min i d≤x
  · exact .inr u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  by_cases y : 1≤j ∨ d=2*m
  · exact False.elim ((f.protect g (by omega) y p.1).blocks p.2)
  omega

theorem Hole.step (g : F a c r d m s) (f : Hole a c r d m i P)
    (l : x=2*a ∧ d≠2*m ∨ 2*a+min i d≤x) :
    Hole a c r d m i (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.floor; have := f.up; have := f.valid
  refine ⟨f.toPost.stay (by omega),f.floor,f.up,f.valid,?_⟩
  intro j h w; exact ⟨f.stock _ h w,by unfold D; omega⟩

end
end EvenG
