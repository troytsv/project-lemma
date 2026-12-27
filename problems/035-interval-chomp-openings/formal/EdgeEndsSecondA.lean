import EdgeEndsFirst
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem endZero (s : Size a c) (f : Floor a c P) (d : Clear a c P)
    (h : edge a P=1) (n : N c P%2=1) (o : O a c P%2=0) : Return a c I P := by
  have := s.width; have := s.offset
  obtain ⟨f',g⟩ := pin2 s f
  have q : back a (cut a c P 2)=15 ∨ back a (cut a c P 2)=23 := by
    unfold edge at h; omega
  have e : W a c (cut a c P 2)=0 := by
    apply pop0; intro z i j p; have t := d _ p.1; unfold plain at t; omega
  refine .inr ⟨_,f.three.2.2,.inr (terminal s ⟨⟨?_,.inl f',?_⟩,fun _ => f',
    .inl ⟨.inr q,?_⟩,by rw [e],fun k => False.elim (k e)⟩)⟩
  · intro z p; have v := d _ p.1; have r := p.2; unfold D at r
    unfold plain at v; unfold middle high; omega
  · rw [show N c (cut a c P 2)=N c P from cPop (by omega) (by omega)]; exact n
  rw [show O a c (cut a c P 2)=O a c P from cPop (by omega) (by omega)]; exact o

theorem atLast (s : Size a c) (w : Strips a c) (u : Shut a c P) (f : Floor a c P)
    (n : N c P%2=0) (o : O a c P%2=0) (h : edge a P=1)
    (l : 3≤x) (r : x<c) (p : P x) (pc : P c)
    (z : Z a c (cut a c P x)%2=1) (d : Clear a c (duo a c P x c)) :
    Good a c (duo a c P x c) := by
  have := s.width; have := s.offset
  have m : cut a c P x c := survives pc (by omega) (by omega)
  have n1 := nStep s l (by omega) p
  have n2 := nStep s (by omega) (by omega) m
  obtain ⟨e,_⟩ := sameHeads (P:=P) (x:=x) (y:=c) s (by omega) (by omega) (by omega) (by omega)
  have v : Z a c (duo a c P x c)=Z a c (cut a c P x) := by
    apply popEq; intro y i j
    exact ⟨fun q => q.1,fun q => ⟨q,by have r := q.2; unfold D at r ⊢; omega⟩⟩
  refine w.three ((u.after s x).after s c)
    ⟨floorD s f (by omega) (by omega) (by omega) (by omega),d⟩ ?_ ?_ (by omega) (by omega)
  · unfold duo; omega
  unfold duo O; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact o

theorem replyQ (s : Size a c) (w : Strips a c) (u : Shut a c P) (f : Floor a c P)
    (h : edge a P=1) (t : toe a P=0) (n : N c P%2=0) (o : O a c P%2=0)
    (z : Z a c P%2=1) (k : P (c+1)) (l : a-3≤x) (r : x<a) (p : P x)
    (safe : ¬mark a c (cut a c P x)) (d : Clear a c (duo a c P x (c+1))) :
    Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  have g : Five.small 7 (back a (cut a c P x)) := by
    rw [← (front7 _).mpr f.three,← frontEq (x:=x) s (by omega)]
    exact Classical.byContradiction fun j => safe (.inl j)
  have q := (moveQ s l (by omega) p g).1 (maskNormal s f h t)
  have b : twoBit (back a (cut a c P x)) := by
    have ne : back a (cut a c P x)≥8 := by
      obtain ⟨y,⟨i,v⟩,a'⟩ := edgePoint h
      have p' := survives (a:=a) (c:=c) (x:=x) a' (by omega) (by omega)
      unfold back
      have y' : y=a ∨ y=a+1 := by omega
      rcases y' with rfl|rfl <;> rw [bit1 p'] <;> omega
    unfold code1 twoBit at q; unfold twoBit; omega
  have pt : cut a c P x (c+1) := survives k (by omega) (by omega)
  have o1 := stayO (P:=P) s l
  have o2 : O a c (cut a c (cut a c P x) (c+1))+1=O a c (cut a c P x) :=
    dPop (by omega) (by omega) (by omega) pt
  refine .inr ⟨_,pt,.inr (seven s w ⟨(u.after s x).after s _,d,?_,?_,by omega,.inr ⟨?_,?_⟩⟩)⟩
  · rw [frontEq s (by omega),frontEq s (by omega)]; exact (front7 _).mpr f.three
  · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact n
  · rwa [backEq s (by omega) (by omega)]
  unfold Z; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact z

structure Second (a c m : Nat) (P : Board) : Prop extends Pack a c m P where
  al : AllLow a c P
  h : edge a P=1
  z : Z a c P%2=1
  bound : m≤2*a+2
  short : toe a P=0 → m≤2*a

theorem Second.ordinary (s : Size a c) (w : Strips a c) (v : Second a c m P)
    (l : 3≤x) (r : x<c+1) (p : P x) (safe : ¬mark a c (cut a c P x)) :
    Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  have z := mustZ s v.toFloor v.n l (by omega) p safe
  have k := v.bound
  rcases bit01 P (a+2) with et|et
  · have b := v.short et
    by_cases e : x=c
    · subst x
      have n := v.n; have o := v.o; have n' := nStep s l r p
      refine endZero s (v.toFloor.after s (lowerFlag s l (by omega))) ?_ ?_ (by omega) ?_
      · intro y t; have j := v.zone _ t.1; have g := t.2; unfold D at g; unfold plain at j ⊢; omega
      · rw [sameEdge s (by omega) (by unfold rim; omega)]; exact v.h
      unfold O; rw [cPop (by omega) (by omega)]; exact o
    have pc := v.al c (by omega)
    refine .inr ⟨_,survives pc (by omega) (by omega),.inr
      (atLast s w v.shut v.toFloor v.n v.o v.h l (by omega) p pc z ?_)⟩
    intro y t; have j := v.zone _ t.1.1; have g := t.2; unfold D at g; unfold plain at j ⊢; omega
  have po := v.al (c+1) (by omega)
  refine .inr ⟨_,survives po (by omega) (by omega),.inr
    (anchorFour s v.toFloor v.n v.o v.h et l (by omega) ⟨by omega,by omega⟩ p po z ?_)⟩
  intro y t; have j := v.zone _ t.1.1; have g := t.2; unfold D at g; unfold plain at j ⊢; omega

#print axioms Second.ordinary
#print axioms replyQ
end
end EdgeEnds
