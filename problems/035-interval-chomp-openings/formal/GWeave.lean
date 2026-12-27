import GYEnd
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- After a short move the two remaining upper intervals can be
    shortened in pairs. Their left endpoints identify the two cases. -/
def limits (d m t v w : Nat) :=
  (t=1 ∨ 2≤t ∧ t%2=0) ∧ t≤v ∧ v<w ∧ w≤m ∧ v%2=t%2 ∧ (w-v)%2=1 ∧
    (d=2*m → v<m-1)

def ends (a m w : Nat) (P : Board) :=
  (w=m ∧ P (a-3) ∧ P (a-2) ∧ P (a-1)) ∨
  (w=m-2 ∧ P (a-3) ∧ ¬P (a-2) ∧ ¬P (a-1)) ∨
  (w=m-1 ∧ P (a-3) ∧ P (a-2) ∧ ¬P (a-1)) ∨
  (w=m-3 ∧ ¬P (a-3) ∧ (P (a-2) ↔ P (a-1)))

def strip (r t v w j : Nat) := (1-t%2≤j ∧ j<t) ∨ (r+v≤j ∧ j<r+w)

structure Weave (a c r d m t v w : Nat) (P : Board) : Prop where
  row : GRow a c d P
  small : ∀ z, P z → z<2*a
  size : limits d m t v w
  bands : ∀ j, j<a → (T a P j ↔ strip r t v w j)
  last : ends a m w P
  botEq : bot a P%2=t%2

def fabric (a c r d m : Nat) (P : Board) := ∃ t v w, Weave a c r d m t v w P

theorem Weave.lane (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    Lane a c r d m t P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := b.size; unfold limits at u
  refine ⟨b.row,b.small,by omega,?_⟩
  intro j h p; have y := (b.bands _ h).mp p; unfold strip at y; omega

theorem Weave.fullL (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : x<t) : P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := b.size; unfold limits at u
  have y := (b.bands (t-1) (by omega)).mpr (.inl (by omega))
  exact b.row.2.2 _ y _ (.inl (by omega)) (by unfold D; omega)

theorem Weave.fullR (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : v<x) (k : x≤d+1) : P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := b.size; unfold limits at u
  have y := (b.bands (r+v) (by omega)).mpr (.inr (by omega))
  exact b.row.2.2 _ y _ (.inl (by omega)) (by unfold D; omega)

theorem Weave.fence (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    ∃ j, m-1≤j ∧ j<d-m ∧ v<j ∧ P j := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := b.size; unfold limits at u
  exact ⟨d-m-1,by omega,by omega,by omega,b.fullR g (by omega) (by omega)⟩

theorem Weave.calm (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    ¬bell d m P := by
  obtain ⟨_,l,h,_,p⟩ := b.fence g
  exact shut l h p

end
end EvenG
