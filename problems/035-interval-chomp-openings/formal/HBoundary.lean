import HLastC
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem Window.both (g : FieldG a c r d m s) (f : Window a c r d m s m 0 P) :
    Window a c r d m s m 2 (duo a c P (2*a+1) (2*a+0)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨(f.toPost.stay (by omega)).stay (by omega),f.floor,f.up,f.valid,
    .inr ⟨rfl,rfl⟩,?_⟩
  intro j h
  have p := (f.stock _ h).mpr (Nat.zero_le j)
  constructor
  · intro t; have := t.2; have := t.1.2; unfold D at *; omega
  intro v; exact ⟨⟨p,by unfold D; omega⟩,by unfold D; omega⟩

theorem Window.emptyLoss (g : FieldG a c r d m s) (f : Window a c r d m s m 2 P) :
    Loss a c (triple a) P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have gone : ¬C a P 0 := fun t => by have := (f.stock _ (by omega)).mp t; omega
  refine recursion.mpr ⟨fun u=>u.1 (Ready.ends g.toFrame f.front (by omega) (by omega)),?_⟩
  rintro ⟨x,p,w⟩
  have v := f.below g (x:=x) ⟨p,w⟩
  rcases f.roof _ v p with h|h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
    have e := (f.stock j (by omega)).mp p
    exact (f.protect g (by omega) (.inl e) p).blocks w
  exact gone (f.front.2.2 x p _ (.inr (by omega)) (by unfold D; omega))

theorem Window.support (g : FieldG a c r d m s) (f : Window a c r d m s i 0 P)
    (u : goodAt a c (triple a) P x) : 2*a+min i s≤x := by
  have v := f.below g u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
  apply Nat.le_of_not_gt; intro t
  by_cases z : j=0
  · subst j; exact (f.noFirst g).blocks u.2
  by_cases h : 2≤j ∨ i≠m ∧ 0=0
  · exact (f.protect g (j:=j) (by omega) h u.1).blocks u.2
  have l : j=1 := by omega
  have k : i=m := by omega
  subst j; subst i
  have := g.room; have := g.zone; have := g.step; have := g.big
  exact (recursion.mp u.2).2 ⟨2*a+0,(before (by omega)).mpr ((f.stock 0 (by omega)).mpr
    (Nat.zero_le _)),(f.both g).emptyLoss g⟩

end
end EvenH
