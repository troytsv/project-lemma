import DuoPassOpenLow
import CrestPassHigh
namespace Screen.DuoPass.Opening
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

theorem double (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2) (jl : 2≤j) (ju : j≤m)
    (e : j%2=0) :
    Loss a c off (duo a c (ground a c i) (3*a+j) (3*a+1)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e
  let R:=duo a c (ground a c i) (3*a+j) (3*a+1)
  let S:Board:=fun z=>R z ∧ z≤4*a
  let T:Board:=fun z=>4*a+k+j+1≤z ∧ z<5*a
  have f : Room a c (3*a) R:=kept s.toSize (room s il) (by omega) (by omega)
  have g : Room a c (3*a) S := by
    refine ⟨⟨⟨fun x p=>f.ok.1 _ p.1,?_⟩,fun x l u=>⟨f.gen _ l u,by omega⟩⟩,
      fun x l u=>⟨f.haveAt _ l u,by omega⟩⟩
    rintro y ⟨p,t⟩ z w d e
    exact ⟨f.ok.2 y p z w d e,by omega⟩
  have w : Y.Core a c m j S := by
    refine ⟨g,jl,ju,?_,⟨⟨⟨⟨by omega,phys s (by omega),by omega⟩,by unfold D;omega⟩,
      by unfold D;omega⟩,by omega⟩,fun _ p=>p.2⟩
    intro z u;unfold S R duo cut ground D
    rw [and_iff_right (phys s (by omega : 2*a≤3*a+z))];omega
  have eq : R=augment S T := by
    funext z;apply propext
    refine ⟨fun p=>?_,fun p=>p.elim (fun q=>q.1) (fun q=>?_)⟩
    · by_cases l:z≤4*a
      · exact .inl ⟨p,l⟩
      have :=p.1.1.1;have :=p.1.2;have :=p.2;unfold D at *
      exact .inr ⟨by omega,by omega⟩
    have :=q.1;have :=q.2
    exact ⟨⟨⟨by omega,phys s (by omega),by omega⟩,by unfold D;omega⟩,by unfold D;omega⟩
  change Loss a c off R
  rw [eq]
  refine Y.rise s w (fun _ p=>p) ?_
  rw [popfull (by intro z l u;exact ⟨l,u⟩)]
  omega

theorem middle (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2) :
    Loss a c off (duo a c (ground a c i) (4*a+2) (4*a)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  let R:=duo a c (ground a c i) (4*a+2) (4*a)
  have full (z) (l : 4*a+3≤z) (u : z<5*a) : R z ↔ z≠4*a+i :=
    ⟨fun p=>p.1.1.2.2,fun p=>⟨⟨⟨by omega,phys s (by omega),p⟩,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine FifthHigh.oneLoss (P:=R) s.toSize s.e s.l s.w
    (FifthHigh.one s (FifthHigh.leaves s))
    ⟨⟨((haveRoom s il).toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨(haveRoom s il).haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩,fun _ p=>p.1.1.1,?_,?_⟩
    (.inl ((full _ (by omega) (by omega)).mpr (by omega)))
  · intro z u;unfold R duo cut ground D
    rw [and_iff_right (phys s (by omega : 2*a≤4*a+z))];omega
  have e:=popDrop (P:=fun _=>True) (Q:=R) (x:=4*a+i)
    (by omega : 4*a+3≤4*a+i) (by omega : 4*a+i<5*a) trivial
    (by intro z l u;rw [full z l u];simp)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at e;omega

theorem endPoint (s : Params a c r m) (l : 10≤m) (w : 3*m≤r) (il : 4≤i) (iu : i≤m-2) :
    Loss a c off (duo a c (ground a c i) (4*a-1) (3*a+1)) := by
  have sz:=bounds s l w
  have :=sz.sum;have :=sz.offset;have :=sz.w;have :=sz.l
  have eq : duo a c (ground a c i) (4*a-1) (3*a+1) =
    clip (5*a) (duo a c (bare a c) (4*a-1) (3*a+1)) := by
    funext z;apply propext
    unfold clip Interval.duo cut D bare board nil ground
    by_cases p : Physical.Board a c z
    · simp [p];omega
    have : z<2*a := Nat.lt_of_not_ge (mt (fun l=>phys sz l) p)
    simp [p];omega
  rw [eq]
  exact EdgeFifth.lastQ s l w

#print axioms endPoint
#print axioms double
#print axioms middle
end
end Screen.DuoPass.Opening
