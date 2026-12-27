module

public import Proof.Rings

@[expose] public section

namespace Thin.Fold.Stable
variable {r m a i k : Int} {D : Design r m a} {s : State} {P : Dot → Prop}
variable (H : Stable D s P)
include H

theorem start (root : D.core P 1) (l : 0≤i) (h : i<m) : P (0,i) := by
  have := D.sizes
  have := D.T.edges
  apply (H.topRow 0).full D.upper (.inl D.reach) _ _ _ l h
  · intro j a b g
    exact (H.upperIn g).1.mpr (H.middle root (by omega) (by omega) (by omega) (by omega))
  · intro j a b g
    exact (H.upperIn g).2.mpr (H.middle root (by omega) (by omega) (by omega) (by omega))
  constructor
  · intro u g
    exact (H.upperIn g).2.mpr (H.middle root (by omega) (by omega) (by omega) (by omega))
  intro u g
  have z := (H.upperIn g).1.mpr (H.middle root (by omega) (by omega) (by omega) (by omega))
  simpa using z

theorem finish (root : D.core P 1) (l : 0≤i) (h : i<m) : P (r,i) := by
  have := D.sizes
  have := D.B.edges
  have b := H.bottomRow 0
  rw [Int.sub_zero] at b
  apply b.full D.upper (.inr D.roomB) _ _ _ l h
  · intro j a b g
    exact (H.lowerIn g).1.mpr (H.middle root (by omega) (by omega) (by omega) (by omega))
  · intro j a b g
    exact (H.lowerIn g).2.mpr (H.middle root (by omega) (by omega) (by omega) (by omega))
  constructor
  · intro u g
    exact (H.lowerIn g).2.mpr (H.middle root (by omega) (by omega) (by omega) (by omega))
  intro u g
  have z := (H.lowerIn g).1.mpr (H.middle root (by omega) (by omega) (by omega) (by omega))
  simpa using z

theorem secondRow (root : D.core P 1) (g : D.slot 0 i) : P (1,i) := by
  have l := D.slotFlip (s:=s) g
  have d := D.slotFits l
  have c := (H.follow l).mp (H.start root d.2.2.1 d.2.2.2)
  rwa [D.invol] at c

theorem penult (root : D.core P 1) (g : D.slot (r-1) i) : P (r-1,i) := by
  have d := D.slotFits (D.slotFlip (s:=s) g)
  apply (H.follow g).mpr
  rw [show r-1+1=r by omega]
  exact H.finish root d.2.2.1 d.2.2.2

theorem onL (root : D.core P 1) (h : D.L.bar k=1) (lo : 0≤k) (hi : k<r) :
    P (k,0) ∧ P (k+1,0) := by
  have := D.sizes
  by_cases z : k=0
  · subst k
    exact ⟨H.start root (by omega) (by omega),H.secondRow root ((D.border lo hi).mpr h)⟩
  by_cases b : k=r-1
  · subst k
    rw [show r-1+1=r by omega]
    exact ⟨H.penult root ((D.border lo hi).mpr h),H.finish root (by omega) (by omega)⟩
  by_cases a : k=1
  · subst k
    have link := H.firstL h
    rcases D.L.nearTop with t|t|⟨t,w⟩
    · have q := H.secondRow root ((D.border (by omega) (by omega)).mpr t)
      exact ⟨q,link.mp q⟩
    · have q := (H.edgeL (by omega) (by omega) t).1.mpr
        (H.middle root (by omega) (by omega) (by omega) (by omega))
      exact ⟨link.mpr q,q⟩
    have q := (D.left.through H.pins.last.last.first.first t w).mp
      (H.start root (i:=0) (by omega) (by omega))
    exact ⟨q,link.mp q⟩
  obtain ⟨x,y⟩ := H.edgeL (by omega) (by omega) h
  have q := H.middle (k:=k) (i:=1) root (by omega) (by omega) (by omega) (by omega)
  exact ⟨x.mpr q,y.mpr q⟩

theorem onR (root : D.core P 1) (h : D.R.bar k=1) (lo : 0≤k) (hi : k<r) :
    P (k,m-1) ∧ P (k+1,m-1) := by
  have := D.sizes
  by_cases z : k=0
  · subst k
    exact ⟨H.start root (by omega) (by omega),H.secondRow root ((D.farBorder lo hi).mpr h)⟩
  by_cases b : k=r-1
  · subst k
    rw [show r-1+1=r by omega]
    exact ⟨H.penult root ((D.farBorder lo hi).mpr h),H.finish root (by omega) (by omega)⟩
  by_cases a : k=1
  · subst k
    have link := H.firstR h
    rcases D.R.nearTop with t|t|⟨t,w⟩
    · have q := H.secondRow root ((D.farBorder (by omega) (by omega)).mpr t)
      exact ⟨q,link.mp q⟩
    · have q := (H.edgeR (by omega) (by omega) t).1.mpr
        (H.middle root (by omega) (by omega) (by omega) (by omega))
      exact ⟨link.mpr q,q⟩
    have q := (D.right.through H.pins.last.last.first.last t w).mp
      (H.start root (i:=m-1) (by omega) (by omega))
    exact ⟨q,link.mp q⟩
  obtain ⟨x,y⟩ := H.edgeR (by omega) (by omega) h
  have q := H.middle (k:=k) (i:=m-2) root (by omega) (by omega) (by omega) (by omega)
  exact ⟨x.mpr q,y.mpr q⟩

end Thin.Fold.Stable
