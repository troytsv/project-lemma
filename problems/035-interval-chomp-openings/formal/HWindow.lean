import HPost
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure Window (a c r d m s i q : Nat) (P : Board) extends Post a c d m i P where
  floor : d≤m+i
  up : i<r
  valid : i%2=1 ∨ s<i
  base : q=0 ∨ q=2 ∧ i=m
  stock : ∀ j, j<min i s → (C a P j ↔ q≤j)

theorem Window.still (f : Window a c r d m s i q P) (l : 2*a+min i s≤x) :
    Window a c r d m s i q (cut a c P x) :=
  ⟨f.toPost.stay (by omega),f.floor,f.up,f.valid,f.base,
    fun j h=> (before (by omega)).trans (f.stock _ h)⟩

theorem Window.countC (g : FieldG a c r d m s) (f : Window a c r d m s i q P)
    (l : v≤a) (w : v≤s ∨ i≤s) :
    cs a P b v = min v i - max b q := by
  have := g.eq; have := g.big; have := f.up
  unfold cs
  rw [Gap.intervalPop (fun _=> True) _ (b:=max b q) (d:=min v i)
    (by omega) (by omega) ?_,popfull (by intros; trivial)]
  intro j t h
  rw [true_and]
  by_cases n : j<i
  · rw [f.stock j (by omega)]; omega
  exact iff_of_false (fun p=>n (f.toPost.bound (by omega) p)) (by omega)

theorem Window.seen (g : FieldG a c r d m s) (p : Window a c r d m s i q P) :
    Seen a c r d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := p.floor; have := p.base
  refine ⟨p.front,fun _=>p.toPost.top p.up,fun j u=>(p.atB _ (by omega)).mpr (by omega),?_⟩
  intro j l h
  rw [p.countC g (by omega) (by omega)]; omega

theorem Window.noA (g : FieldG a c r d m s) (p : Window a c r d m s i q P) :
    ¬Hwin a c P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := p.floor; have := p.up; have := p.valid; have := p.base
  refine Seen.noA g (p.seen g) (.inl ?_) ?_
  · rw [p.toPost.count (by omega),ite_eq_left (show i<a-2 by omega)]; omega
  intro x l u b
  rw [p.toPost.count (by omega)] at b
  split at b
  · rw [p.countC g (by omega) (by omega)]; omega
  rw [p.countC g (by omega) (by omega)]; omega

end
end EvenH
