import DuoPassJState
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem Position.onEven (s : Bounds a c k m) (lift : Narrow.NoX a c k m)
    (g : Position a c k m j t P) (l : 2≤x) (u : x≤a)
    (e : pop (cut a c P (3*a+x)) (4*a+k+3) (5*a)%2=0) : ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  rintro ⟨p,d⟩
  have b : j<x := by
    by_cases y : j<x
    · exact y
    have h : pop (cut a c P (3*a+x)) (4*a+k+3) (5*a)=pop P (4*a+k+3) (5*a) := by
      apply popEq;intro z l u;unfold cut
      exact and_iff_left_of_imp (fun p=>by have :=g.top _ p;unfold D;omega)
    have :=g.odd;omega
  apply (recursion.mp d).2
  refine ⟨4*a+1,⟨g.below 1 (by omega) (by omega) (by omega),by unfold D;omega⟩,?_⟩
  let R := duo a c P (3*a+x) (4*a+1)
  have f : Room a c (3*a) R := kept s.toSize g.f (by omega) (by omega)
  have q0 : R (3*a) := ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have q1 : R (3*a+1) := ⟨⟨g.q1,by unfold D;omega⟩,by unfold D;omega⟩
  have d1 : pop (CrestPass.hole a R) 1 (a+1)%2=0 :=
    Narrow.oddPlus (by omega) (by omega) p (by omega) (leftOne g.debt g.q1) c
  have top (z) (v : R z) : z≤4*a ∨ (4*a+2≤z ∧ z≤4*a+m) ∨ (4*a+k+3≤z ∧ z<5*a) := by
    have :=g.top z v.1.1;have :=v.2;unfold D at this;omega
  have count : pop R (4*a+2) (4*a+m+1)%2=0 := by
    have h := popDrop (Q:=R) (x:=4*a+1) (show 4*a+1≤4*a+1 by omega)
      (show 4*a+1<4*a+m+1 by omega) (g.below _ (by omega) (by omega) (by omega)) (by
        intro z l u;unfold R;rw [duo_eq];unfold Gone D;apply and_congr_right;intro p
        have :=g.top _ p;omega)
    rw [Rim.popAdd R (by omega : 4*a+1≤4*a+2) (by omega),pop0 (by
      intro z l u p;have :=p.2;unfold D at this;omega)] at h
    have :=g.xOdd s;omega
  change Loss a c off R
  by_cases y : ∃ z, 4*a+k+3≤z ∧ z<5*a ∧ R z
  · obtain ⟨z,q,v,w⟩:=y
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤z)
    refine Narrow.bothFree s lift f q0 q1 (fun y p=>by have :=top y p;omega) count ?_ d1
      (fun z l u=>strip s f (by omega) (by omega) w z (by omega) (by omega))
      ⟨j,by omega,by omega,fun h=>g.miss h.1.1⟩
    rw [Gap.add R (j:=4*a+k+3) (by omega) (by omega),pop0 (by intro z l u p;have :=top _ p;omega),
      Nat.zero_add,popEq (Q:=cut a c P (3*a+x)) (by
        intro z l u;exact ⟨fun v=>v.1,fun v=>⟨v,by unfold D;omega⟩⟩)]
    exact e
  refine Narrow.xEven s f q0 q1 (fun z p=>(top z p).imp_right
    (fun d=>d.resolve_right (fun v=>y ⟨z,v.1,v.2,p⟩))) count d1 ?_
  apply maxTwo (i:=x) (j:=x)
  intro z l u h
  by_cases q : z=x
  · exact .inl q
  exact False.elim (h ⟨⟨g.mid s _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
#print axioms Position.onEven

end
end Screen.DuoPass.Y.Jump

