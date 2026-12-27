import NearLineMiddleFringeReserveSpec
import NearLineMiddleFringeRail
import NearLineMiddleFringeReserveRun
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch

theorem maxTraceOdd (b:x≤y) (o:pop P x y%2=1) :
    ∃ z,x≤z ∧ z<y ∧ Run P x z ∧ pop P z y%2=1 ∧ P z ∧ (z+1<y → ¬P (z+1)):=by
  let A : Board:=fun i=>Run P x i ∧ pop P i y%2=1
  have p:A x:=⟨⟨0,.empty⟩,o⟩
  have ne:pop A x (y+1)≠0:=fun n=>popVoid n (by omega) (by omega) p
  obtain ⟨z,l,d,⟨r,t⟩,m⟩:=Gap.popmax ne
  have j:z<y:=by
    by_cases j:z<y
    · exact j
    rw [pop0 (by intro u b d;omega)] at t;omega
  have v:P z:=by
    apply Classical.byContradiction
    intro v
    apply m (z+1) (by omega) (by omega)
    rw [NearRim.popAdd _ (j:=z+1) (by omega) (by omega),
      pop0 (by intro i l e;rw [show i=z by omega];exact v)] at t
    exact ⟨runSkip r v,by omega⟩
  refine ⟨z,l,j,r,t,v,?_⟩
  intro e g
  apply m (z+2) (by omega) (by omega)
  rw [NearRim.popAdd _ (j:=z+2) (by omega) (by omega),
    popfull (by intro i l h;rcases show i=z ∨ i=z+1 by omega with rfl|rfl <;> assumption)] at t
  exact ⟨runTake r v g,by omega⟩

theorem reserveTail (s : Size a c) {q : Nat} (b:1≤q) (qo:q%2=1)
    (low:q≤u) (hi:u<c-2) (r:Run P (3*a+q) (3*a+u)) (odd:pop P (3*a+u) (3*a+(c-2))%2=1)
    (p:P (3*a+u)) (next:u+1<c-2 → ¬P (3*a+(u+1))) (n:¬Bad a c P) :
    Tail a c P u :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  by_cases h:c-5≤u
  · left
    refine ⟨h,?_⟩
    intro z j e g
    have t:z≠3*a+(u+1):=fun d=>next (by omega) (d ▸ g)
    have f:=next (by omega)
    rw [NearRim.popAdd _ (j:=3*a+(u+1)) (by omega) (by omega),
      NearRim.popAdd _ (l:=3*a+(u+1)) (j:=z) (by omega) (by omega),
      popfull (l:=3*a+u) (by intro i l t;rw [show i=3*a+u by omega];exact p),
      pop0 (l:=3*a+(u+1)) (by intro i l t;rw [show i=3*a+(u+1) by omega];exact f),
      popfull (l:=z) (by intro i l t;rw [show i=z by omega];exact g)] at odd
    omega
  have f:=next (by omega)
  by_cases o:u%2=1
  · right
    refine ⟨o,by omega,f,?_⟩
    apply Classical.byContradiction;intro m
    apply n
    refine ⟨u,u+3,by omega,o,by omega,by omega,by omega,odd,.inr ⟨rfl,?_⟩⟩
    intro z j e
    rcases show z=3*a+u ∨ z=3*a+(u+1) ∨ z=3*a+(u+2) by omega with rfl|rfl|rfl
    · exact iff_of_true p rfl
    · exact iff_of_false f (by omega)
    exact iff_of_false m (by omega)
  obtain ⟨t,d,k,w,m,e⟩:=runSuffix r
  have v:=m.resolve_left (by omega)
  apply False.elim;apply n
  refine ⟨t-3*a-1,u+2,by omega,by omega,by omega,by omega,by omega,?_,.inl ?_⟩
  · rw [show 3*a+(t-3*a-1)=t-1 by omega,NearRim.popAdd _ (j:=t) (by omega) (by omega),
      NearRim.popAdd _ (l:=t) (j:=3*a+u) (by omega) (by omega),
      pop0 (l:=t-1) (by intro i b v';rw [show i=t-1 by omega];exact v),popfull e]
    omega
  intro z b h
  by_cases d:z=t-1
  · subst z;exact iff_of_false v (by omega)
  by_cases j:z=3*a+(u+1)
  · subst z;exact iff_of_false f (by omega)
  by_cases y:z=3*a+u
  · subst z;exact iff_of_true p (by omega)
  exact iff_of_true (e _ (by omega) (by omega)) (by omega)

theorem noSwitch (s : Size a c) : NoSwitch a c :=by
  intro P q n b v o t
  obtain ⟨z,g,h,r,e,p,j⟩:=maxTraceOdd (by omega) t
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤z by omega)
  exact ⟨u,by omega,by omega,p,r,reserveTail s b o (by omega) (by omega) r e p
    (fun l=>by rw [←Nat.add_assoc];exact j (by omega)) n⟩

#print axioms noSwitch
#print axioms runEarlier

end
end NearPass.Index
