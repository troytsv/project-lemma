import EdgeFifthLastBase
import DuoPassFifth
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem endPlay (s : Bounds a c k m) (t : inside (4*a+k+2) (5*a-1) W) :
    ¬Loss a c off (cut a c (augment (foot a c) W) (3*a+(k+m-1))) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let x:=3*a+(k+m-1)
  let U : Board := fun z=>W z ∧ ¬D a c x z
  have w : inside (4*a+k+2) (5*a-1) U := fun _ h=>t _ h.1
  by_cases e : pop U (4*a+k+2) (5*a-1)%2=0
  · have shape : Interval.duo a c (augment (foot a c) W) x (4*a)=
        augment (Interval.duo a c (foot a c) x (4*a)) U := by
      funext z;apply propext
      constructor
      · rintro ⟨⟨v,d⟩,b⟩
        exact v.elim (fun h=>.inl ⟨⟨h,d⟩,b⟩) (fun h=>.inr ⟨h,d⟩)
      rintro (p|p)
      · exact ⟨⟨.inl p.1.1,p.1.2⟩,p.2⟩
      exact ⟨⟨.inr p.1,p.2⟩,by have :=w _ p;unfold D;omega⟩
    intro h
    apply (Interval.recursion.mp h).2
    refine ⟨4*a,⟨.inl (footTop s),by unfold D;omega⟩,?_⟩
    change Loss a c off (Interval.duo a c (augment (foot a c) W) x (4*a))
    rw [shape]
    exact ((footBase s).pair s).reduced s (fun z=>z.2 (.inl rfl)) w e
  obtain ⟨z,_,_,h⟩:=popPoint (P:=U) (l:=4*a+k+2) (r:=5*a-1) (by omega)
  obtain ⟨y,pt,lo⟩:=bottom z h
  have d:=pt.2
  have :=w _ pt
  unfold x D at d
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤y)
  have least (z) (v : W z) : 4*a+k+u≤z := by
    by_cases b : D a c x z
    · unfold x D at b;have :=t _ v;omega
    exact lo z ⟨v,b⟩
  by_cases g : u=m-2
  · exact endOdd s t pt.1 (by omega) (by omega) least (.inl ⟨g,rfl⟩)
  exact endOdd s t pt.1 (by omega) (by omega) least (.inr ⟨by omega,rfl⟩)

theorem fullLast (s : Bounds a c k m) (t : inside (4*a+k+2) (5*a-1) W)
    (e : pop W (4*a+k+2) (5*a-1)%2=0) :
    Loss a c off (augment (foot a c) W) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  apply carry (fun z w=>by have :=w.2.1;omega) (by omega) t e _ (by omega)
  intro V v _ x p
  by_cases ex : x=3*a+(k+m-1)
  · rw [ex];exact endPlay s v
  by_cases b : ∃ z, 4*a+k+2≤z ∧ z<5*a-1 ∧ ¬D a c x z
  · obtain ⟨y,q,d,g⟩:=(footBase s).clear s p ex b
    exact clearing v d q g
  have eq : cut a c (augment (foot a c) V) x=cut a c (foot a c) x := by
    funext z;apply propext
    refine ⟨?_,fun q=>⟨.inl q.1,q.2⟩⟩
    rintro ⟨w,d⟩
    exact w.elim (fun u=>⟨u,d⟩) (fun u=>False.elim (b ⟨z,(v z u).1,(v z u).2,d⟩))
  rw [eq]
  exact fun g=>(Interval.recursion.mp ((footBase s).loss s)).2 ⟨x,p,g⟩

open Layers
theorem lastQ {r : Nat} (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) :
    Loss a c off (clip (5*a) (Interval.duo a c (bare a c) (4*a-1) (3*a+1))) := by
  have sz:=bounds s h w
  have :=sz.sum;have :=sz.offset;have :=sz.w;have :=sz.e
  let W : Board := fun z=>4*a+(a-c)+2≤z ∧ z<5*a-1
  have eq : clip (5*a) (Interval.duo a c (bare a c) (4*a-1) (3*a+1))=
      augment (foot a c) W := by
    funext z;apply propext
    unfold clip Interval.duo cut D bare board nil augment foot W
    by_cases p : Physical.Board a c z
    · simp [p];omega
    have : z<2*a := Nat.lt_of_not_ge (mt (fun l=>footPhys sz l) p)
    simp [p];omega
  rw [eq]
  apply fullLast sz (fun _ t=>t)
  rw [popfull (by intro z l u;exact ⟨l,u⟩)]
  omega
#print axioms fullLast
#print axioms lastQ
end
end Screen.DuoPass.EdgeFifth
