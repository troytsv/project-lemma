import INotch
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Notch.hitAt (g : Zone a c r d m s) (b : Notch a c r d s t P)
    (l : m≤i) (h : i<d) (w : bs a P 0 i%2=0)
    (u : i-m≤j) (v : j<i) (p : C a P j) :
    underA a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have y : bs a (cut a c P (2*a+j)) 0 i=bs a P 0 i :=
    popEq (fun _ _ z=>skipC (by omega) (by omega))
  have z : cs a (cut a c P (2*a+j)) (i-m) i+1=cs a P (i-m) i := by
    apply popDrop u v p
    intro k _ u; exact and_congr_right fun _=>by unfold D; omega
  have k : cs a P (i-m) i%2≠0 := fun q=>b.quiet g
    ⟨_,by omega,(b.front.late g.toShape l h).mpr ⟨w,q⟩⟩
  exact ⟨i,by omega,(Ready.late g.toShape (b.front.cutAt (by omega)) l h).mpr
    ⟨y ▸ w,by omega⟩⟩

theorem Notch.hitC (g : Zone a c r d m s) (b : Notch a c r d s t P)
    (l : 1≤j) (u : j<t) (z : t<s-1 ∨ T a P s ∨ j<t-1) :
    underA a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.short; have := b.enough; have := b.odd
  have p := b.lock j l u z
  by_cases q : j<t-1
  · let i := max (m+1) (j+1+(j+1)%2)
    have w : m≤i ∧ i≤t-1 ∧ i-m≤j ∧ j<i ∧ i%2=0 := by unfold i; omega
    have v := b.prefix g (i:=i) (by omega)
    rw [ite_eq_right (by omega)] at v
    exact b.hitAt g w.1 (by omega) (by omega) (by omega) (by omega) p
  refine b.hitAt g (i:=t+2) (by omega) (by omega) ?_ (by omega) (by omega) p
  by_cases h : t+2≤s
  · have v := b.prefix g h
    rw [ite_eq_left (by omega)] at v; omega
  have h1 : T a P s := (z.resolve_left (by omega)).resolve_right q
  have v := b.prefix g (Nat.le_refl s)
  rw [ite_eq_left b.short] at v
  unfold bs at *
  rw [show t+2=s+1 by omega,pop,ite_eq_left (by omega),bit1 h1]; omega
end
end Isle
