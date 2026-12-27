import NearLineMiddlePassShell
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

def mates (a c x y : Nat) (P : Board) :=
  ∃ i j, P i ∧ P j ∧ i≠j ∧ i<j+a ∧ j<i+a ∧ (x=i ∨ x=j) ∧ Shell a c y (duo a c P i j)

theorem Shell.lowPair (s : Size a c) (b : Shell a c y P)
    (l : a≤i) (u : i+1<a+y) (h : i%2=a%2)
    (p : P i) (q : P (i+1)) : Shell a c y (duo a c P i (i+1)) := by
  have := s.width;have := s.offset;have := s.even;have := b.even;have := b.bound
  have := duoCount (a:=a) p q (by omega) l (by omega : i<2*a) (by omega) (by omega) (by omega) c
  refine ⟨duoFrame b.frame l (by omega),b.bound,b.even,fun t=>b.absent t.1.1,
    fun t=>b.last t.1.1,fun z t=>b.shape z t.1.1,
    b.left.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) h,
    b.right.byEq (by omega) ?_,b.edge.byEq (by unfold k;omega) ?_,
    b.row.restrict (i:=i+a) (by omega) ?_ (by omega),by have := b.count;unfold above at *;omega⟩
  · intro z j r;exact duoSame (by omega) (by omega) (by omega) (by omega)
  · intro z j r;unfold k at j;exact duoSame (by omega) (by omega) (by omega) (by omega)
  intro z j r
  rw [duoEq]
  exact and_congr_right (fun _=>by unfold D;omega)

/-- Every other pair lies above the low B run, so only the selected
    two points are affected below the end of the board. -/
theorem Shell.rightPair (s : Size a c) (b : Shell a c y P)
    (l : a+y<i) (u : i+1<a+(c-3)) (h : i%2=(a+y+1)%2)
    (p : P i) (q : P (i+1)) : Shell a c y (duo a c P i (i+1)) := by
  have := s.width;have := s.offset;have := s.even;have := b.even;have := b.bound
  have := duoCount (a:=a) p q (by omega) (by omega : a≤i) (by omega : i<2*a)
    (by omega) (by omega) (by omega) c
  refine ⟨duoFrame b.frame (by omega) (by omega),b.bound,b.even,fun t=>b.absent t.1.1,
    fun t=>b.last t.1.1,fun z t=>b.shape z t.1.1,
    b.left.byEq (by omega) ?_,
    b.right.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) h,
    b.edge.byEq (by unfold k;omega) ?_,b.row.byEq (by omega) ?_,
    by have := b.count;unfold above at *;omega⟩
  all_goals intro z j r;try unfold k at j
  all_goals exact duoSame (by omega) (by omega) (by omega) (by omega)

theorem Shell.edgePair (s : Size a c) (b : Shell a c y P)
    (l : a+k a c≤i) (u : i+1<2*a-1) (h : i%2=(a+k a c)%2)
    (p : P i) (q : P (i+1)) : Shell a c y (duo a c P i (i+1)) := by
  have := s.width;have := s.offset;have := s.even;have := b.even;have := b.bound
  unfold k at l
  have := duoCount (a:=a) p q (by omega) (by omega : a≤i) (by omega : i<2*a)
    (by omega) (by omega) (by omega) c
  refine ⟨duoFrame b.frame (by omega) (by omega),b.bound,b.even,fun t=>b.absent t.1.1,
    fun t=>b.last t.1.1,fun z t=>b.shape z t.1.1,
    b.left.byEq (by omega) ?_,b.right.byEq (by omega) ?_,
    b.edge.drop (by unfold k;omega) (fun _ _ _=>duoBefore (by omega) (by omega)) h,
    b.row.byEq (by omega) ?_,by have := b.count;unfold above at *;omega⟩
  all_goals intro z j r;exact duoSame (by omega) (by omega) (by omega) (by omega)

theorem Shell.midPair (s : Size a c) (b : Shell a c y P)
    (l : a+(c-3)≤i) (u : i<a+k a c) (l' : a+(c-3)≤j) (u' : j<a+k a c)
    (e : i≠j) (p : P i) (q : P j) : Shell a c y (duo a c P i j) := by
  have := s.width;have := s.offset;have := s.even;have := b.even;have := b.bound
  have t : a+k a c<2*a := by unfold k;omega
  have := duoCount (a:=a) p q e (by omega : a≤i) (by omega : i<2*a)
    (by omega) (by omega) (by omega) c
  refine ⟨duoFrame b.frame (by omega) (by omega),b.bound,b.even,fun t=>b.absent t.1.1,
    fun t=>b.last t.1.1,fun z t=>b.shape z t.1.1,
    b.left.byEq (by omega) ?_,b.right.byEq (by omega) ?_,
    b.edge.byEq (by unfold k;omega) ?_,b.row.byEq (by omega) ?_,
    by have := b.count;unfold above at *;omega⟩
  all_goals intro z d r;exact duoSame (by omega) (by omega) (by omega) (by omega)

theorem Shell.crestPair (s : Size a c) (b : Shell a c y P)
    (l : 2*a≤i) (u : i+1<2*a+y) (h : i%2=(2*a)%2) :
    Shell a c y (duo a c P i (i+1)) := by
  have := s.width;have := s.offset;have := s.even;have := b.even;have := b.bound
  refine ⟨duoFrame b.frame (by omega) (by omega),b.bound,b.even,fun t=>b.absent t.1.1,
    fun t=>b.last t.1.1,fun z t=>b.shape z t.1.1,
    b.left.byEq (by omega) ?_,b.right.byEq (by omega) ?_,
    b.edge.byEq (by unfold k;omega) ?_,
    b.row.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) h,?_⟩
  · intro z d r;exact duoSame (by omega) (by omega) (by omega) (by omega)
  · intro z d r;exact duoSame (by omega) (by omega) (by omega) (by omega)
  · intro z d r;exact duoSame (by omega) (by omega) (by omega) (by omega)
  have e : above a (duo a c P i (i+1))=above a P :=
    popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  rw [e,b.count]

end
end NearPass.Band
