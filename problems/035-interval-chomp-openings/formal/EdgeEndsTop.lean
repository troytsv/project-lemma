import EdgeEndsShelf
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

structure Top (a c : Nat) (P : Board) : Prop extends Pack a c (2*a) P where
  al : AllLow a c P
  h : edge a P=0
  mn : MinZ a c (a+c-2) P
  z : Z a c P=2

theorem topGood (s : Size a c) (w : Strips a c) (v : Top a c P) : Good a c P := by
  have := s.width; have := s.offset
  refine strategy (Top a c) ?_ (v.zone.sz s) v
  intro Q u
  have h := u.h; have z := u.z; have t := u.mn.toe0
  refine ⟨safeN s u.toFloor u.n,?_⟩
  intro x p
  by_cases safe : mark a c (cut a c Q x)
  · exact .inl safe
  have l := restrictX s u.toFloor u.n p safe
  have i := u.zone x p; unfold plain at i
  by_cases r : x<c+1
  · have z' := mustZ s u.toFloor u.n l (by omega) p safe
    have mn := holdA s u.mn l r z'
    have b := mn.2.2.1.2; unfold D at b
    have f : Deck a c (cut a c Q x) := by
      refine ⟨u.toFloor.after s (lowerFlag s l (by omega)),?_⟩
      intro y q; have k := u.zone _ q.1; have g := q.2; unfold plain at k; unfold D at g; omega
    obtain ⟨q,ii,jj,z0⟩ := mn.lower s f.toFloor
    have n := u.n; have o := u.o; have n' := nStep s l r p
    obtain ⟨f',k,g,e,t'⟩ := cutA s f ii jj q
    have o' : O a c (cut a c Q x)=O a c Q := cPop (by omega) (by omega)
    have h' := sameEdge (P:=Q) (x:=x) s (by omega) (by unfold rim; omega)
    have t'' := mn.toe0
    exact .inr ⟨_,q,.inr (ground s ⟨f',.one (by omega) (by omega) (by omega) (by omega) (by omega)⟩)⟩
  by_cases j : x<a+4-2*c
  · exact u.toRack.oPair s w (by omega) (.inr ⟨.inl h,by omega,t⟩) ⟨by omega,j⟩ p
  by_cases k : x<a
  · exact False.elim (safe (.inl (qLock s u.toFloor (by omega) k (.inl h))))
  by_cases k' : x<a+2
  · have := lessEdge s ⟨by omega,k'⟩ p; omega
  by_cases j : x<a+c+1
  · have z' : Z a c (cut a c Q x)+1=Z a c Q := dPop (by omega) (by omega) j p
    obtain ⟨y,i',j',q⟩ := popPoint (show Z a c (cut a c Q x)≠0 by omega)
    have z'' : Z a c (duo a c Q x y)+1=Z a c (cut a c Q x) := dPop (by omega) i' j' q
    have g := (u.toPack.step s (x:=x) (by omega) (by omega) (by omega)).step s
      (x:=y) (by omega) (by omega) (by omega)
    refine .inr ⟨_,q,.inr (firstGood s w (P:=duo a c Q x y) ⟨⟨⟨g.toFloor,g.shut,
      g.zone.enlarge (by omega),g.n,g.o⟩,?_⟩,?_,by omega,.inl (by omega)⟩)⟩
    · unfold duo; rw [g.zone.extend s]; exact g.even
    left; unfold duo; rw [sameEdge s (by omega) (by unfold rim; omega),
      sameEdge s (by omega) (by unfold rim; omega)]; exact h
  refine u.toPack.pair s (by omega) (by omega) (by omega) p ?_
  intro T g' e _ z' f
  obtain ⟨m,n,q,j⟩ := u.mn
  exact ⟨g',fun y k => (f y (by omega)).mpr (u.al y k),by omega,
    ⟨m,n,(f _ (by omega)).mpr q,fun y l r p => j y l r ((f y (by omega)).mp p)⟩,by omega⟩

#print axioms topGood
end
end EdgeEnds
