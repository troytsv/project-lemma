import HTips
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

structure OddPath (a c d m i : Nat) (P : Board) extends Dome a c d m i 0 P where
  odd : i%2=1
  pin : 1<i → P (a-1)
  single : ∀ j, j<m → (P j ↔ j≠i)

theorem OddPath.count (u : OddPath a c d m i P) : Xn P m=m-1 := by
  have := popDrop (Q:=P) (P:=fun _=>True) (Nat.zero_le _) u.valid True.intro
    (by intro y _ l; rw [u.single _ l,true_and])
  rw [popfull (P:=fun _=>True) (by intros; trivial)] at this; unfold Xn; omega

theorem OddPath.quiet (g : FieldG a c r d m s) (u : OddPath a c d m i P) : ¬clue a m P := by
  have := g.par; have := g.step; have := u.odd; have := u.valid
  rintro ⟨t,⟨l,h,w,p⟩|⟨_,w,_⟩|⟨_,_,v⟩⟩
  · rw [u.slots.sum (by omega)] at w
    have v : J a P=1 := bit1 (u.pin (by omega))
    unfold Xn at p; rw [popfull (fun j _ k=>u.first j (by omega))] at p; omega
  · rw [u.slots.sum (by omega)] at w; omega
  rw [u.count] at v; omega

theorem OddPath.xTrap (g : FieldG a c r d m s) (u : OddPath a c d m i P) (h : j<m)
    (p : P j) : clue a m (cut a c P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := u.odd; have := u.valid
  have n := (u.single j h).mp p
  have v := u.slots.shrink g h
  by_cases k : j<i ∧ 0<j ∧ j%2=0
  · refine ⟨j+1,.inl ⟨by omega,by omega,?_,?_⟩⟩
    · rw [v.sum (by omega)]; omega
    have e : J a (cut a c P j)=1 := bit1 ⟨u.pin (by omega),by unfold D; omega⟩
    have z := cutX g (t:=j+1) (by omega) (by omega) p
    have w : Xn P (j+1)=j+1 := by
      unfold Xn; rw [popfull (fun y _ l=>u.first _ (by omega)),Nat.sub_zero]
    omega
  refine ⟨m+1,.inr (.inr ⟨rfl,?_,?_⟩)⟩
  · rw [v.tail (by omega) (by omega)]; omega
  have := u.count; have := cutX g h (Nat.le_refl _) p; omega

theorem OddPath.wTrap (g : FieldG a c r d m s) (u : OddPath a c d m i P)
    (l : a≤x) (h : x<a+i) (p : P x) : clue a m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := u.odd; have := u.valid
  refine ⟨m,.inr (.inl ⟨rfl,?_,?_⟩)⟩
  · have w := dropW g (l:=0) (t:=m) l (by omega) (by omega) p
    rw [u.slots.sum (by omega)] at w; omega
  rw [keepX (by omega),u.count]; omega

theorem OddPath.pinTrap (g : FieldG a c r d m s) (u : OddPath a c d m i P)
    (l : 1<i) : clue a m (cut a c P (a-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨2,.inl ⟨by omega,by omega,?_,?_⟩⟩
  · rw [nextW g (by omega) rfl,u.slots.sum (by omega)]; omega
  rw [keepX (by omega),cutJ]
  unfold Xn; rw [popfull (fun j _ p=>u.first j (by omega))]

end
end EvenH
