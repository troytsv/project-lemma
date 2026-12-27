import EdgeEndsWider
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem outX (s : Size a c) (f : Floor a c P) (d : Below a c (2*a+2) P)
    (h : edge a P=2) (n : N c P%2=1) (o : O a c P%2=0) (op : O a c P≠0)
    (l : ∀ y, a+c+2≤y → P y → 2*a+4-c≤y)
    (e : pop P (a+c+2) (2*a+1)%2=0) : Good a c (cut a c P 1) := by
  have := s.width; have := s.offset
  obtain ⟨i,j⟩ := pin1 s f
  have := proper P a; have k := proper P (a+1)
  unfold edge at h
  have b : O a c (cut a c P 1)=O a c P := cPop (by omega) (by omega)
  refine wider s ⟨?_,i,by omega,?_,by omega,by omega,?_⟩
  · intro y p
    have w := d _ p.1; have v := p.2; unfold D at v
    unfold plain at w; unfold middle extended
    by_cases t : a+c+2≤y
    · have := l _ t p.1; omega
    omega
  · rw [show N c (cut a c P 1)=N c P from cPop (by omega) (by omega)]; exact n
  rw [popAdd _ (show a+c+2≤2*a+4-c by omega) (by omega),pop0 (l:=a+c+2)
    (by intro y i j p; have := l y i p; omega),Nat.zero_add] at e
  have p : pop (cut a c P 1) (2*a+4-c) (2*a+1)=pop P (2*a+4-c) (2*a+1) := by
    apply popEq; intro y i j; exact ⟨fun t => t.1,fun t => ⟨t,by unfold D; omega⟩⟩
  rwa [p]

structure Single (a c t : Nat) (P : Board) : Prop extends Floor a c P where
  shut : Shut a c P
  zone : Below a c (2*a+1) P
  mn : MinZ a c t P
  last : t<a+c
  odd : t%2=1
  z : Z a c P=1
  h : edge a P=0 ∨ edge a P=2
  n : N c P%2=1
  o : O a c P%2=0
  op : O a c P≠0
  pc : P c
  e : pop P (a+c+2) (2*a+1)%2=1
  lo : ∀ y, a+c+2≤y → P y → t+a+1≤y+c

theorem Single.high (s : Size a c) (u : Single a c t P) (h : a+2<x) (r : x<a+c+1)
    (p : P x) : x=t := by
  have := s.width; have := s.offset
  have mn := u.mn; have z := u.z
  by_cases e : x=t
  · exact e
  have k : Z a c (cut a c P x)+1=Z a c P := dPop (by omega) (by omega) r p
  exact False.elim (popVoid (show Z a c (cut a c P x)=0 by omega) (by have := mn.1; omega) mn.2.1
    (preserveMin s mn (by omega) e).2.2.1)

theorem Single.fix (s : Size a c) (w : Strips a c) (u : Single a c t P)
    (l : 3≤x) (r : x+a≤t) (p : P x) (i : a+c+2≤y) (j : y<2*a+1) (q : P y) :
    Good a c (duo a c P x y) := by
  have := s.width; have := s.offset; have := u.last
  have n := u.n; have o := u.o; have e := u.e
  have z : Z a c (cut a c P x)=0 := by
    apply pop0; intro z f g h
    have b := h.2; unfold D at b; exact u.mn.2.2.2 _ f (by omega) h.1
  have h0 := u.lo _ i q
  have g : cut a c P x y := ⟨q,by unfold D; omega⟩
  have k : pop (cut a c P x) (a+c+2) (2*a+2)=pop P (a+c+2) (2*a+1) := by
    rw [popAdd _ (show a+c+2≤2*a+1 by omega) (by omega),
      pop0 (l:=2*a+1) (by intro v h _ p; have b := u.zone _ p.1; unfold plain at b; omega),Nat.add_zero]
    apply popEq; intro v h k; exact ⟨fun b => b.1,fun b => ⟨b,by have := u.lo _ h b; unfold D; omega⟩⟩
  have f : pop (duo a c P x y) (a+c+2) (2*a+2)+1=pop (cut a c P x) (a+c+2) (2*a+2) :=
    dPop (by omega) i (by omega) g
  have b := nStep s l (by omega) p
  have h := u.h
  have eh := (sameHeads (P:=P) (x:=x) (y:=y) s l (by omega) (by omega) (by omega)).1
  have z' : Z a c (duo a c P x y)=0 := voidCut z
  apply firstGood s w
  refine ⟨⟨⟨floorD s u.toFloor l (by omega) (by omega) (by omega),(u.shut.after s x).after s y,
    ((u.zone.after x).after y).enlarge (by omega),?_,?_⟩,by omega⟩,by omega,by omega,.inl z'⟩
  · rw [show N c (duo a c P x y)=N c (cut a c P x) from cPop (by omega) (by omega)]; omega
  unfold duo O; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact o

theorem Single.pin (s : Size a c) (u : Single a c t P) (l : x≤2)
    (safe : ¬mark a c (cut a c P x)) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  have ok : Five.small (front (cut a c P x)) (back a (cut a c P x)) :=
    Classical.byContradiction fun j => safe (.inl j)
  have h := u.h
  by_cases k : x=0
  · subst x; exact False.elim (pin0 s u.toFloor ok)
  have g := pinXY s u.toFloor (show x=1 ∨ x=2 by omega) ok
  rcases g with ⟨f,_,v⟩|⟨_,_,_⟩
  · have h' : edge a P=2 := by unfold edge at h ⊢; omega
    have j : x=1 := by
      by_cases t : x=2
      · subst x; have := (pin2 s u.toFloor).1; omega
      omega
    subst x
    have ev := u.e
    obtain ⟨y,i,j,q⟩ := popPoint (show pop P (a+c+2) (2*a+1)≠0 by omega)
    have ti := u.lo y i q; have := u.mn.1
    have v' : pop (cut a c P y) (a+c+2) (2*a+1)+1=pop P (a+c+2) (2*a+1) :=
      dPop (by omega) i j q
    refine .inr ⟨_,show cut a c P 1 y from ⟨q,by unfold D; omega⟩,.inr ?_⟩
    change Good a c (duo a c P 1 y)
    rw [swapped]
    refine outX s (u.toFloor.after s (lowerFlag s (by omega) (by omega)))
      ((u.zone.after y).enlarge (by omega)) ?_ ?_ ?_ ?_ ?_ (by omega)
    · rw [sameEdge s (by omega) (by unfold rim; omega),h']
    · unfold N; rw [cPop (by omega) (by omega)]; exact u.n
    · rw [stayO s (by omega)]; exact u.o
    · rw [stayO s (by omega)]; exact u.op
    intro z i p; have := u.lo z i p.1; omega
  omega

#print axioms Single.pin
#print axioms Single.fix
end
end EdgeEnds
