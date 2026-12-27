import IMiddle
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Near.low (g : Zone a c r d m s) (f : Near a c r d s P) (l : 1≤t)
    (h : t+m<d) : underA a c (cut a c P (a+t)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have k := popDrop (Q:=T a (cut a c P (a+t))) (l:=0) (r:=s+1) (x:=t)
    (by omega) (by omega) (f.west t (by omega)) (fun _ _ _=>topMove (by omega) (by omega))
  rw [popfull (P:=T a P) (fun z _ u=>f.west z (by omega))] at k
  refine ⟨s+1,by omega,(Ready.late g.toShape (f.front.cutAt (by omega)) (by omega) (by omega)).mpr
    ⟨by unfold bs; omega,?_⟩⟩
  unfold cs; rw [pop0 (by intro j u v p; exact p.2 (by unfold D; omega))]

theorem Near.evenFail (g : Zone a c r d m s) (f : Near a c r d s P)
    (l : d≤t+m) (u : t≤s) (e : t%2=0) : underA a c (cut a c P (a+t)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have b := popDrop (Q:=T a (cut a c P (a+t))) (l:=0) (r:=t+1) (x:=t)
    (by omega) (by omega) (f.west t u) (fun _ _ _=>topMove (by omega) (by omega))
  rw [popfull (P:=T a P) (fun z _ h=>f.west z (by omega))] at b
  refine ⟨t+1,by omega,(Ready.late g.toShape (f.front.cutAt (by omega)) (by omega) (by omega)).mpr
    ⟨by unfold bs; omega,?_⟩⟩
  unfold cs
  rw [Gap.add _ (j:=t) (by omega) (by omega),
      popfull (fun z e h=>⟨f.saved z (by omega) (by omega),by unfold D; omega⟩),
      pop0 (by intro z l h p; exact p.2 (by unfold D; omega))]
  omega

structure Notch (a c r d s t : Nat) (P : Board) : Prop extends Anchored a c r d P where
  enough : d≤t+(c-1)
  short : t<s
  odd : t%2=1
  block : ∀ j, j<s → (T a P j ↔ j≠t)
  lock : ∀ j, 1≤j → j<t → (t<s-1 ∨ T a P s ∨ j<t-1) → C a P j
  roof : ∀ z, 2*a≤z → P z → z<2*a+t ∨ 3*a+(t-(c-1))≤z ∧ z<3*a+t

theorem Near.hit (g : Zone a c r d m s) (f : Near a c r d s P)
    (l : d≤t+m) (u : t<s) (e : t%2=1) : Notch a c r d s t (cut a c P (a+t)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  refine ⟨⟨f.front.cutAt (by omega),fun j v h=>⟨f.side _ v h,by unfold D; omega⟩,
    ⟨f.fixed,by unfold D; omega⟩⟩,by omega,u,e,?_,?_,?_⟩
  · intro j h; rw [topMove (by omega) (by omega),and_iff_right (f.west j (by omega))]
  · intro j v h _; exact ⟨f.saved j v (by omega),by unfold D; omega⟩
  intro z h p; have := p.2; unfold D at this; omega
end
end Isle
