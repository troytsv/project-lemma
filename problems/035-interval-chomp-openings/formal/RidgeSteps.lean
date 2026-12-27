import StarEnd
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
structure Ridge (a c r m : Nat) (P : Board) : Prop extends Roof a c r m P where
  gap : clear a r P
  firstB : T a P 0
  lowEnd : ∀ i, i<r → T a P i → i<m

structure Arch (a c r m : Nat) (P : Board) : Prop extends Ridge a c r m P where
  na : bot a P%2=1
  nb : low a r P%2=1
  nh : high a r P%2=1
  nc : num a P%2=0
  two : T a P (a-1) → top a P 0 → T a P (a-2)

theorem Ridge.sub (s : Ridge a c r m P) (b : Roof a c r m Q)
    (u : ∀ i, T a Q i → T a P i) (l : T a Q 0) : Ridge a c r m Q :=
  ⟨b,fun i d p j e f w => s.gap i d (u i p) j e f (u j w),l,fun i d p => s.lowEnd i d (u i p)⟩

theorem Ridge.zero (s : Ridge a c r m P) : P 0 :=
  s.closed (a+0) s.firstB _ (by have := s.eq; have := s.pos; unfold D; omega)

theorem Ridge.dropB (s : Ridge a c r m P) (b : Roof a c r m Q)
    (u : ∀ i, T a Q i → T a P i) (e : endRow a Q) :
    Loss a c off Q ↔ rule a r Q := loss ⟨b.field e,fun i d p j e f w => s.gap i d (u i p) j e f (u j w)⟩

theorem Ridge.takeFar (s : Ridge a c r m P) (l : r≤y) (u : y<a) (_q : P y) :
    endRow a (cut a c P y) ∧ low a r (cut a c P y)=low a r P ∧
      high a r (cut a c P y)=pop (T a P) r y := by
  have := s.away
  have := s.short
  refine ⟨?_,popEq ?_,?_⟩
  · intro i w
    have := cutFloor s.toCeiling u w
    have := s.limit _ w.1; omega
  · intro i _ d
    rw [hitLow s.toRange u d]; exact and_iff_left (by omega)
  · unfold high
    rw [Gap.add _ (j:=y) l (by omega),pop0 (l:=y) (r:=a) (by
      intro i b f w; have := w.2; rw [s.compare u f] at this; omega),Nat.add_zero]
    apply popEq; intro i b d
    exact and_iff_left (by rw [s.compare u (by omega)]; omega)

theorem Ridge.farEven (s : Ridge a c r m P) (na : bot a P%2=1)
    (nb : low a r P%2=0) (nh : high a r P%2=1) : ¬Loss a c off P := by
  obtain ⟨j,l,u,p,k⟩ := popMin (show high a r P≠0 by omega)
  have q : P j := s.closed (a+j) p j (by have := s.eq; have := s.pos; unfold D; omega)
  obtain ⟨e,d,v⟩ := s.takeFar l u q
  have := bd u q c
  rw [pop0 k] at v
  exact fun w => (recursion.mp w).2 ⟨j,q,
    (s.dropB (s.stay _) (fun _ t => t.1) e).mpr (.inl ⟨by omega,by omega,by omega⟩)⟩

theorem Ridge.farOdd (s : Ridge a c r m P) (na : bot a P%2=0)
    (nb : low a r P%2=1) (nh : high a r P%2=1) (C : ¬endRow a P)
    (h : ¬(T a P (a-1) ∧ high a r P=1)) : ¬Loss a c off P := by
  have := s.pos
  have := s.away
  have := s.size
  have := s.length
  have := s.cm
  have := s.even
  obtain ⟨j,l,u,p,k⟩ := popMin (show high a r P≠0 by omega)
  obtain ⟨y,v,b,q,single⟩ : ∃ y, j<y ∧ y<a ∧ P y ∧ pop (T a P) r y=1 := by
    by_cases e : pop (T a P) (j+1) a≠0
    · obtain ⟨y,l',h',p',g⟩ := popMin e
      refine ⟨y,l',h',s.closed (a+y) p' y (by unfold D; omega),?_⟩
      refine popSingle l l' p ?_
      intro i b w f
      have : j≤i := Nat.le_of_not_gt fun e => k _ b e f
      have : i≤j := Nat.le_of_not_gt fun e => g _ e w f
      omega
    have only (i) (d : r≤i) (f : i<a) (q : T a P i) : i=j := by
      have : j≤i := Nat.le_of_not_gt fun e => k _ d e q
      exact Nat.le_antisymm (Nat.le_of_not_gt fun u => e (Nat.ne_of_gt (contains u f q))) this
    have mx : j<a-1 := by
      apply Nat.lt_of_not_ge; intro f
      apply h; exact ⟨by rw [show a-1=j by omega]; exact p,popSingle l u p only⟩
    have q : P (a-1) := by
      apply Classical.byContradiction; intro n
      apply C; intro z g
      have := s.limit _ g
      exact n (s.closed (2*a+z) g (a-1) (by unfold D; omega))
    exact ⟨a-1,mx,by omega,q,popSingle l mx p (fun i d v => only i d (by omega))⟩
  obtain ⟨e,d,t⟩ := s.takeFar (by omega) b q
  have := bd b q c
  have w : first a r (cut a c P y) 0 :=
    ⟨by omega,(hitLow s.toRange b (by omega)).mpr ⟨s.firstB,by omega⟩,by intro i l; omega⟩
  exact fun v => (recursion.mp v).2 ⟨y,q,(s.dropB (s.stay _) (fun _ t => t.1) e).mpr
     (.inr ⟨by omega,by omega,0,w,by omega⟩)⟩
end
end Layers
