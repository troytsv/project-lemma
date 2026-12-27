import GWeaveParity
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.roll (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : v<x) (h : x≤d+1) (p : win a c d m P x) : returnTo a c r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have q := b.oddRight g l (by omega) p
  have z : high a r (cut a c P x)=pop (fun _=>True) (r+x) (r+w) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j q u; rw [hitHigh g.toRange (by omega) (by omega) q u,b.bands _ u]
    unfold strip; simp only [true_and]; omega
  rw [z,popfull (fun _ _ _=>True.intro)] at q
  have e := (b.protect g p (by omega)).1
  refine b.paired g (by omega) p.1 (by omega) (b.fullR g (x:=v+1) (by omega) (by omega))
    (by omega) (i:=t) (j:=x) (k:=w) (by unfold limits; omega) rfl ?_
    (untouched g b.last (by omega) (by omega))
  intro i h
  unfold strip D; omega

theorem Weave.tailParity (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : a-3≤x) (h : x<a) (p : win a c d m P x) :
    (min (r+w) x-(r+v))%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have q := b.oddRight g (by omega) h p
  have z : high a r (cut a c P x)=pop (fun _=>True) (r+v) (min (r+w) x) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j q u
    change (T a P j ∧ ¬D a c x (a+j)) ↔ _
    rw [b.bands _ u]
    unfold strip D; simp only [true_and]; omega
  rwa [z,popfull (fun _ _ _=>True.intro)] at q

end
end EvenG
