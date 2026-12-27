import HOddClear
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure EvenPath (a c d m i : Nat) (P : Board) extends Dome a c d m i 1 P where
  two : 2≤i
  even : i%2=0
  pin : P (a-1)

theorem EvenPath.quiet (u : EvenPath a c d m i P) : ¬clue a m P := by
  have := u.two; have := u.even; have := u.valid
  have j : J a P=1 := bit1 u.pin
  rintro ⟨t,⟨l,v,k,w⟩|⟨_,v,_⟩|⟨_,v,_⟩⟩
  · rw [u.slots.sum (by omega)] at k
    unfold Xn at w
    rw [popfull (fun y _ h=>u.first _ (by omega))] at w; omega
  · rw [u.slots.sum (by omega)] at v; omega
  rw [u.slots.tail (by omega) u.valid] at v; omega

theorem EvenPath.xTrap (g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (u : j<m) (h : ¬(2≤min i j ∧ min i j%2=0)) : clue a m (cut a c P j) := by
  have v := f.slots.shrink g u
  apply trap g
  · rw [v.sum (by omega)]; omega
  rw [v.tail (by omega) (by omega)]; omega

theorem EvenPath.wTrap (g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (l : a≤x) (h : x<a+i) (p : P x) : clue a m (cut a c P x) := by
  have := f.two; have := f.valid; have := f.even
  have ne : x≠a+0 := fun y=>by
    have := (f.slots 0 (by omega)).mp (show P (a+0) from y ▸ p); omega
  apply trap g
  · have w := dropW g (l:=0) (t:=m) l (by omega) (by omega) p
    rw [f.slots.sum (by omega)] at w; omega
  have w := dropW g (l:=1) (t:=m+1) (by omega) (by omega) (by omega) p
  rw [f.slots.tail (by omega) f.valid] at w; omega

theorem EvenPath.pinTrap (g : FieldG a c r d m s) (f : EvenPath a c d m i P) :
    clue a m (cut a c P (a-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.two
  refine ⟨1,.inl ⟨by omega,by omega,?_,?_⟩⟩
  · rw [nextW g (by omega) rfl,f.slots.sum (by omega)]; omega
  rw [keepX (by omega),cutJ]
  unfold Xn; rw [popfull (fun j _ p=>f.first j (by omega))]

theorem EvenPath.more (g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (u : j<m) (h : 2≤min i j ∧ min i j%2=0) :
    EvenPath a c d m (min i j) (cut a c P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨f.toDome.smaller g u,h.1,h.2,⟨f.pin,by unfold D; omega⟩⟩

theorem EvenPath.again (g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (h : ring d m x ∨ tipZone a m i x) :
    EvenPath a c d m i (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ring tipZone at h
  exact ⟨f.toDome.stay g (by omega) (by omega),f.two,f.even,
    ⟨f.pin,by unfold D; omega⟩⟩

theorem EvenPath.choice (_g : FieldG a c r d m s) (f : EvenPath a c d m i P)
    (o : Xn P m%2=1) :
    ∃ j, P j ∧ j<m ∧ 2≤min i j ∧ min i j%2=0 := by
  have := f.two; have := f.valid; have := f.even
  by_cases h : 2<i
  · exact ⟨2,f.first _ h,by omega,by omega,by omega⟩
  have e : pop P 0 2=2 := by rw [popfull (fun j _ k=>f.first j (by omega))]
  unfold Xn at o; rw [Gap.add P (j:=2) (by omega) (by omega)] at o
  obtain ⟨j,v,u,p⟩ := popPoint (show pop P 2 m≠0 by omega)
  exact ⟨j,p,u,by omega,by omega⟩

end
end EvenH
