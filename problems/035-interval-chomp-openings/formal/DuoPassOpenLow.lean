import DuoPassJGap
import CoastPassFlexFinal
import EdgeFifthLastQ
namespace Screen.DuoPass.Opening
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

theorem haveRoom (s : Bounds a c k m) (l : 4≤i) :
    Room a c (4*a) (ground a c i) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  apply frontRoom s.region (by omega)
  refine ⟨fun _ p=>p.2.1,fun _ l p=>⟨by omega,p,by omega⟩,?_⟩
  rintro y ⟨e,_,q⟩ x p d
  unfold D at d;exact ⟨by omega,p,by omega⟩

theorem room (s : Bounds a c k m) (l : 4≤i) : Room a c (3*a) (ground a c i) :=
  ⟨(haveRoom s l).toReady,fun _ l u=>(haveRoom s ‹4≤i›).haveAt _ l (by omega)⟩

theorem phys (s : Bounds a c k m) (b : 2*a≤z) : Physical.Board a c z := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  rw [show z=2*a+(z-2*a) by omega];exact fullAfter s.region (by omega) _

theorem simple (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2)
    (jl : 1≤j) (ju : j≤m) (tl : m<t) (tu : t<k+m) (v : t≤k ∨ j=m)
    (p : j=m ∨ j<i ∧ j%2=1) :
    Loss a c off (duo a c (ground a c i) (3*a+j) (3*a+t)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e
  let R:=duo a c (ground a c i) (3*a+j) (3*a+t)
  have q (z) (l : 3*a≤z) (u : z≤4*a) : ground a c i z:=⟨by omega,phys s (by omega),by omega⟩
  have full (z) (l : 3*a≤z) (u : z≤4*a) (b:z≠3*a+j) (g:z≠3*a+t) : R z :=
    ⟨⟨q z l u,by unfold D;omega⟩,by unfold D;omega⟩
  have cap (z) (p:R z) : z<4*a+j := by
    have :=p.1.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
  have d : pop (CrestPass.hole a R) 1 (a+1)%2=0 := by
    refine Narrow.two (by omega) (by omega) (by omega) (by omega)
      (q _ (by omega) (by omega)) (q _ (by omega) (by omega)) (by omega) ?_ c
    unfold Narrow.even
    rw [pop0 (by intro z l u p;exact p (q _ (by omega) (by omega)))]
  have few : pop (CrestPass.hole a R) (m+1) (k+1)≤2 := by
    apply maxTwo (i:=t) (j:=t)
    intro z l u p;by_cases b:z=t
    · exact .inl b
    exact False.elim (p (full _ (by omega) (by omega) (by omega) (by omega)))
  have f : Room a c (3*a) R:=kept s.toSize (room s il) (by omega) (by omega)
  have q0:=full (3*a) (by omega) (by omega) (by omega) (by omega)
  have same : R (4*a) ↔ R (3*a+k+m) :=
    iff_of_true (full _ (by omega) (by omega) (by omega) (by omega)) (full _ (by omega) (by omega) (by omega) (by omega))
  by_cases b : j=1
  · exact Narrow.bare s f q0 (fun z p=>by have :=cap z p;omega) (.inr same) d few
  refine Narrow.xMatch s f q0 (full _ (by omega) (by omega) (by omega) (by omega)) same
    (fun z p=>by have :=cap z p;omega) ?_ d few
  rw [Gap.add R (by omega : 4*a+1≤4*a+j) (by omega),
    pop0 (l:=4*a+j) (by intro z l u p;have :=cap z p;omega),Nat.add_zero]
  have eq (z) (l : 4*a+1≤z) (u : z<4*a+j) : R z ↔ z≠4*a+i :=
    ⟨fun p=>p.1.1.2.2,fun p=>⟨⟨⟨by omega,phys s (by omega),p⟩,by unfold D;omega⟩,by unfold D;omega⟩⟩
  rcases p with w|w
  · have e:=popDrop (P:=fun _=>True) (Q:=R) (x:=4*a+i)
      (by omega : 4*a+1≤4*a+i) (by omega : 4*a+i<4*a+j) trivial
      (by intro z l u;rw [eq z l u];simp)
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at e;omega
  rw [popfull (by intro z l u;exact (eq z l u).mpr (by omega))]
  omega
#print axioms simple
end
end Screen.DuoPass.Opening
