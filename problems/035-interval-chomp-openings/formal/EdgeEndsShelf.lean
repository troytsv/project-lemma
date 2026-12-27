import EdgeEndsFour
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

structure Shelf (a c t : Nat) (P : Board) : Prop extends Rack a c (2*a+2) P where
  al : AllLow a c P
  h : edge a P=0 ∨ edge a P=2
  z : Z a c P%2=1
  e : pop P (a+c+2) (2*a+2)%2=1
  mn : MinZ a c t P
  evenT : t%2=0
  last : t<a+c

theorem Shelf.lower (s : Size a c) (w : Strips a c) (v : Shelf a c t P)
    (l : low a c x) (p : P x) : Good a c (duo a c P x (t-a+1)) := by
  have := s.width; have := s.offset; have := s.odd
  have := v.last; have := v.evenT; have := v.mn.1
  obtain ⟨i,j⟩ := l
  have n := v.n; have o := v.o; have h := v.h
  have q := v.al (t-a+1) (by omega)
  have d : ¬D a c x (t-a+1) := by unfold D; omega
  have mn := (v.mn.o (x:=x) s ⟨i,j⟩).after s (x:=t-a+1) (by omega) (by omega)
  have z : Z a c (duo a c P x (t-a+1))=1 := by
    apply popSingle (by omega) (by omega) mn.2.2.1
    intro y l r b
    have k := b.2; unfold D at k
    have m : t≤y := Nat.le_of_not_gt fun e => mn.2.2.2 y l e b
    omega
  have n' := cntN s p q d; have o' := cntO s p q d
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at n'
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at o'
  have h' := (sameHeads s (x:=x) (y:=t-a+1) (P:=P) (by omega) (by omega) (by omega) (by omega)).1
  refine eight s w ⟨(v.shut.after s _).after s _,
    ⟨floorD s v.toFloor (by omega) (by omega) (by omega) (by omega),?_⟩,mn,by omega,
    by omega,by omega,by omega⟩
  intro y b
  have k := v.zone _ b.1.1; unfold plain at k
  have l := b.1.2; have r := b.2; unfold D at l r; omega

theorem Shelf.pair (s : Size a c) (v : Shelf a c t P)
    (i : a+2≤x) (j : x<a+c+1) (p : P x) (l : a+c+2≤y) (r : y<2*a+2) (q : P y) :
    Pack a c (2*a+2) (duo a c P x y) ∧ AllLow a c (duo a c P x y) ∧
    edge a (duo a c P x y)=edge a P ∧ Z a c (duo a c P x y)+1=Z a c P := by
  have := s.width; have := s.offset
  have d : ¬D a c x y := by unfold D; omega
  have e := v.e
  have e' := cnt (l:=a+c+2) (r:=2*a+2) (by omega) (by omega) p q d
  have z' := cntZ (by omega) (by omega) p q d
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at e'
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at z'
  exact ⟨⟨(v.toRack.high s (by omega)).high s (by omega),by omega⟩,
    (v.al.high s (by omega)).high s (by omega),
    by unfold duo; rw [sameEdge s (by omega) (by unfold rim; omega),
      sameEdge s (by omega) (by unfold rim; omega)],by omega⟩

theorem Shelf.other (s : Size a c) (w : Strips a c) (v : Shelf a c t P)
    (i : a+2≤x) (j : x<a+c+1) (p : P x) (l : a+c+2≤y) (r : y<2*a+2) (q : P y)
    (e : x≠t ∨ Z a c P=1) : Good a c (duo a c P x y) := by
  have := s.width; have := s.offset; have := v.mn.2.1
  have h := v.h; have z := v.z
  obtain ⟨u,a',e',z'⟩ := v.pair s i j p l r q
  apply firstGood s w
  refine ⟨u,by omega,by omega,?_⟩
  rcases e with e|e
  · exact .inr ⟨a',t,preserveMin s (preserveMin s v.mn (by omega) e) (by omega) (by omega),v.evenT⟩
  exact .inl (by omega)

theorem Shelf.answer (s : Size a c) (w : Strips a c) (v : Shelf a c t P)
    (p : P x) (neg : rim a x → Return a c I (cut a c P x))
    (firstB : x=t → Return a c I (cut a c P x)) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset; have := v.mn.1; have := v.last
  have h := v.h; have z := v.z
  by_cases safe : mark a c (cut a c P x)
  · exact .inl safe
  have l := restrictX s v.toFloor v.n p safe
  have i := v.zone x p; unfold plain at i
  by_cases r : x<c+1
  · exact v.toRack.attackA s w (by omega) h v.mn v.evenT (v.al.nonzero s) l r p safe
  by_cases j : x<a+4-2*c
  · exact solved (v.al (t-a+1) (by omega)) (by unfold D; omega) (v.lower s w ⟨by omega,j⟩ p)
  by_cases k : x<a
  · exact False.elim (safe (.inl (qLock s v.toFloor (by omega) k h)))
  by_cases e : x<a+2
  · exact neg ⟨by omega,e⟩
  by_cases b : x=t
  · exact firstB b
  by_cases m : x<a+c+1
  · have ev := v.e
    obtain ⟨y,i',j',q⟩ := popPoint (show pop P (a+c+2) (2*a+2)≠0 by omega)
    exact solved q (by unfold D; omega) (v.other s w (by omega) m p i' j' q (.inl b))
  have ex : ∃ y, a+2≤y ∧ y<a+c+1 ∧ P y ∧ (y≠t ∨ Z a c P=1) := by
    by_cases u : Z a c P=1
    · exact ⟨t,by omega,by omega,v.mn.2.2.1,.inr u⟩
    apply Classical.byContradiction; intro no
    exact u (popSingle (by omega) (by omega) v.mn.2.2.1 (fun y j k q =>
      Classical.byContradiction fun n => no ⟨y,j,k,q,.inl n⟩))
  obtain ⟨y,i',j',q,b⟩ := ex
  apply solved q (by unfold D; omega)
  rw [swapped]; exact v.other s w i' j' q (by omega) (by omega) p b

#print axioms Shelf.answer
end
end EdgeEnds
