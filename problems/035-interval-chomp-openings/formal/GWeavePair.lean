import GWeaveSize
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def returnTo (a c r d m : Nat) (P : Board) (x : Nat) :=
  ∃ y, cut a c P x y ∧ fabric a c r d m (duo a c P x y)

theorem Weave.paired (_g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : x<a) (p : P x) (l : y<a) (q : P y) (z : y≠x)
    (e : limits d m i j k) (a0 : t%2=i%2)
    (eq : ∀ u, u<a → (strip r t v w u ∧ ¬D a c x (a+u) ∧ ¬D a c y (a+u) ↔ strip r i j k u))
    (en : ends a m k (duo a c P x y)) :
    returnTo a c r d m P x := by
  have q' := (hkeep (c:=c) h l).mpr ⟨q,z⟩
  refine ⟨y,q',i,j,k,b.row.cutAt (by omega) |>.cutAt (by omega),
    fun _ p=>b.small _ p.1.1,e,?_,en,?_⟩
  · intro u l
    change (T a P u ∧ ¬D a c x (a+u)) ∧ ¬D a c y (a+u) ↔ _
    rw [b.bands u l,and_assoc]; exact eq u l
  have := bd h p c; have := bd l q' c; have := b.botEq
  unfold duo; omega

theorem untouched (g : F a c r d m s) (e : ends a m w P)
    (l : x≤d+1) (u : y≤d+1) : ends a m w (duo a c P x y) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have k (i) (p : a-3≤i) (q : i<a) : duo a c P x y i ↔ P i :=
    ⟨fun h=>h.1.1,fun t=>⟨⟨t,by unfold D; omega⟩,by unfold D; omega⟩⟩
  unfold ends
  rw [k _ (by omega) (by omega),k _ (by omega) (by omega),k _ (by omega) (by omega)]
  exact e

theorem Weave.idle (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (q : P x) (l : t≤x) (u : x≤v) : returnTo a c r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  obtain ⟨y,h,k,p,n⟩ := popOther l (by show x<v+1; omega) q (b.isolated g)
  refine b.paired g (by omega) q (by omega) p n b.size rfl ?_
    (untouched g b.last (by omega) (by omega))
  intro j h
  unfold strip D; omega

end
end EvenG
