import RidgeSteps
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

theorem Arch.base (s : Arch a c r m P) : Loss a c off (cap a P) := by
  have := s.na
  have := s.nb
  have := s.nh
  have := s.even
  have := s.rd
  have := s.pos
  have ll : low a r (cap a P)=low a r P := popEq (fun _ _ d => sec (by omega))
  have hh : high a r (cap a P)=high a r P := popEq (fun _ _ d => sec d)
  have bb := botCap a P
  exact (loss (a:=a) (r:=r) ⟨s.fieldCap,fun i d g j e u t => s.gap _ d g.1 _ e u t.1⟩).mpr
    (.inr ⟨by omega,by omega,0,⟨by omega,(sec (by omega)).mpr s.firstB,by intro i h; omega⟩,by omega⟩)

theorem Arch.one (s : Arch a c r m P) (h : ¬endRow a P) : T a P 1 := by
  apply Classical.byContradiction
  intro n
  have only (i) (p : top a P i) : i=0 := by
    apply Classical.byContradiction; intro e
    exact n (cDown s.toCeiling p (x:=1) (by omega)).1
  have q : top a P 0 := by
    apply Classical.byContradiction; intro r; apply h
    intro i v; exact r ((only _ v) ▸ v)
  have := s.rd
  have := s.nc
  have d : num a P=1 := popSingle (by omega) (by omega) q (fun i _ _ => only i)
  omega

theorem Ridge.zeroB (s : Ridge a c r m P) (na : bot a P%2=0)
    (ne : low a r P%2≠high a r P%2) (l : low a r P%2=0 → T a P 1) :
    ¬Loss a c off P := by
  have := s.rd
  have := s.pos
  have := s.size
  have := s.away
  have := s.even
  have e : endRow a (cut a c P (a+0)) := fun _ t => Nat.not_lt_zero _ (cutB s.toCeiling (by omega) t)
  have := ld s.toRange (by omega) s.firstB
  have := intact (a:=a) (P:=P) 0 c
  intro w
  refine (recursion.mp w).2 ⟨a+0,s.firstB,(s.dropB (s.stay _) (fun _ t => t.1) e).mpr ?_⟩
  by_cases m : low a r P%2=0
  · exact .inr ⟨by omega,by omega,1,⟨by omega,(topMove (by omega) (by omega)).mpr
      ⟨l m,by omega⟩,by intro j d t; exact t.2 (.inl (by omega))⟩,by omega⟩
  exact .inl ⟨by omega,by omega,by omega⟩

theorem Ridge.pivot (s : Ridge a c r m P)
    (p : T a P (a-1)) (hh : high a r P=1) : Fork a c r m P := by
  have := s.rd
  exact ⟨s.toRoof,s.firstB,s.lowEnd,p,fun _ d e => uniqueAt (by omega) (by omega) p hh d e⟩

theorem Ridge.last0 (s : Ridge a c r m P) (na : bot a P%2=0)
    (p : T a P (a-1)) (hh : high a r P=1) (z : ¬endRow a P)
    (q : ¬top a P 0) : ¬Loss a c off P := by
  have := s.size
  have := s.away
  have := s.rd
  have f := s.pivot p hh
  have k : P 1 := by
    apply Classical.byContradiction; intro n
    apply z; intro j t
    by_cases u : j=0
    · exact q (u ▸ t)
    exact n (cDown s.toCeiling t (x:=1) (by omega)).2
  obtain ⟨l,w⟩ := removeInner s.toRoof s.firstB (x:=1) (by omega) (by omega) (.inl rfl)
  have g := f.inner (x:=1) (by omega) (by omega)
  have e : endRow a (cut a c P 1) := by
    intro i p; have := w i p; subst i; exact q p.1
  exact fun r => (recursion.mp r).2 ⟨1,k,g.starBottom e
    (by have := bd (a:=a) (by omega) k c; omega) l⟩

theorem Ridge.last1 (s : Ridge a c r m P) (na : bot a P%2=0)
    (nb : low a r P%2=1) (p : T a P (a-1)) (hh : high a r P=1)
    (q : top a P 0) (t : num a P%2=0) : ¬Loss a c off P := by
  have := s.rd
  have f := s.pivot p hh
  obtain ⟨i,_,u,g,k⟩ := popOther (by omega) (by omega) q t
  obtain ⟨b,d⟩ := keepAB a c i P
  have ff := f.sub (s.stay (2*a+i)) (fun _ t => t.1) ((d _ (by omega)).mpr s.firstB)
    ((d _ (by omega)).mpr p)
  have := numCut s.toCeiling g
  have l : low a r (cut a c P (2*a+i))=low a r P := popEq (fun _ _ v => d _ (by omega))
  exact fun w => (recursion.mp w).2 ⟨2*a+i,g,star ⟨ff,by omega,by omega,
    ⟨q,by unfold D; omega⟩,by omega⟩⟩
end
end Layers
