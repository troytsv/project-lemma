import EdgeEndsSolo
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

structure Four (a c : Nat) (P : Board) : Prop extends Pack a c (2*a+2) P where
  al : AllLow a c P
  h : edge a P=2
  mn : MinZ a c (a+4) P
  z : Z a c P%2=0
  lower : pop P (a+c+2) (2*a+6-c)%2=0
  top : ∀ x, 2*a+6-c≤x → P x → P (2*a+1)

theorem Four.layer (s : Size a c) (v : Four a c P) : pop P (2*a+6-c) (2*a+2)%2=0 := by
  have := s.width; have := s.offset
  have g := v.even; have h := v.lower
  rw [popAdd _ (show a+c+2≤2*a+6-c by omega) (by omega)] at g; omega

theorem Four.apex (s : Size a c) (w : Strips a c) (v : Four a c P) (p : P (2*a+1)) :
    Good a c (duo a c P (2*a+1) 5) := by
  have := s.width; have := s.offset; have := s.odd
  have mn := (v.mn.after s (x:=2*a+1) (by omega) (by omega)).after s (x:=5) (by omega) (by omega)
  have z : Z a c (duo a c P (2*a+1) 5)=1 := by
    apply popSingle (by omega) (by omega) mn.2.2.1
    intro y i j q; have b := q.2; unfold D at b
    have h : a+4≤y := Nat.le_of_not_gt fun g => mn.2.2.2 _ i g q
    omega
  have p5 := v.al 5 (by omega)
  have k := cntN s p p5 (by unfold D; omega)
  have o := cntO s p p5 (by unfold D; omega)
  have n := v.n; have o' := v.o; have op := v.al.nonzero s
  have eh := (sameHeads (P:=P) (x:=2*a+1) (y:=5) s (by omega) (by omega) (by omega) (by omega)).1
  have h := v.h
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at k
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at o
  have low : ∀ y, a+c+2≤y → duo a c P (2*a+1) 5 y → a+4+a+1≤y+c := by
    intro y i q; have g := q.2; unfold D at g; omega
  apply singleGood s w
  refine ⟨floorD s v.toFloor (by omega) (by omega) (by omega) (by omega),
    (v.shut.after s _).after s _,?_,mn,by omega,by omega,z,by omega,by omega,by omega,by omega,
    (duo_eq ..).mpr ⟨v.al c (by omega),by unfold Gone D; omega⟩,?_,low⟩
  · intro y q
    have g := q.1.2; have l := v.zone _ q.1.1; unfold D at g; unfold plain at l ⊢; omega
  have h' := v.layer s
  rw [pop,ite_eq_left (by omega),bit1 p] at h'
  have e : pop (duo a c P (2*a+1) 5) (a+c+2) (2*a+1)=pop P (2*a+6-c) (2*a+1) := by
    rw [popAdd _ (show a+c+2≤2*a+6-c by omega) (by omega),
      pop0 (l:=a+c+2) (by intro y i j q; have b := q.2; unfold D at b; omega),Nat.zero_add]
    apply popEq; intro y i j
    rw [duo_eq]; exact and_iff_left (by unfold Gone D; omega)
  rw [e]; omega

theorem Four.attack (s : Size a c) (w : Strips a c) (v : Four a c P)
    (l : 3≤x) (r : x<c+1) (p : P x) (safe : ¬mark a c (cut a c P x)) :
    Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  have z := mustZ s v.toFloor v.n l (by omega) p safe
  have mn := holdA s v.mn l r z
  have g := mn.2.2.1.2; unfold D at g
  have i : 5≤x := by omega
  have n := v.n; have o := v.o; have op := v.al.nonzero s; have h := v.h
  have n' := nStep s l r p
  have o' : O a c (cut a c P x)=O a c P := cPop (by omega) (by omega)
  have h' := sameEdge (x:=x) (P:=P) s (by omega) (by unfold rim; omega)
  have low : ∀ y, a+c+2≤y → cut a c P x y → 2*a+6-c≤y := by
    intro y j q; have g := q.2; unfold D at g; omega
  by_cases k : pop (cut a c P x) (a+c+2) (2*a+2)%2=0
  · have p3 := survives (x:=x) (a:=a) (c:=c) (v.al 3 (by omega)) (by omega) (by omega)
    have n'' := nStep s (by omega) (by omega) p3
    have z' : Z a c (duo a c P x 3)=0 := by
      apply pop0; intro y j k q; have d := q.2; unfold D at d
      exact mn.2.2.2 y j (by omega) q.1
    refine .inr ⟨_,p3,.inr (firstGood s w (P:=duo a c P x 3) ⟨⟨⟨floorD s v.toFloor
      (by omega) (by omega) (by omega) (by omega),(v.shut.after s _).after s _,
      (v.zone.after x).after 3,by unfold duo; omega,?_⟩,?_⟩,?_,by omega,.inl z'⟩)⟩
    · rw [show O a c (duo a c P x 3)=O a c (cut a c P x) from cPop (by omega) (by omega)]; omega
    · have b : pop (duo a c P x 3) (a+c+2) (2*a+2)=pop (cut a c P x) (a+c+2) (2*a+2) := by
        apply popEq; intro y i j
        exact ⟨fun q => q.1,fun q => ⟨q,by have := low y i q; unfold D; omega⟩⟩
      rwa [b]
    unfold duo; rw [sameEdge s (by omega) (by unfold rim; omega)]; omega
  obtain ⟨y,j,m,q⟩ := popPoint (show pop (cut a c P x) (a+c+2) (2*a+2)≠0 by omega)
  have d := v.top y (low y j q) q.1
  have t : cut a c P x (2*a+1) := ⟨d,by unfold D; omega⟩
  rw [pop,ite_eq_left (by omega),bit1 t] at k
  have f := v.toFloor.after s (x:=x) (lowerFlag s l (by omega))
  exact .inr ⟨_,f.three.2.1,.inr (outX s f (v.zone.after x) (by omega) (by omega) (by omega)
    (by omega) (fun y i q => by have := low y i q; omega) (by omega))⟩

#print axioms Four.apex
#print axioms Four.attack
end
end EdgeEnds
