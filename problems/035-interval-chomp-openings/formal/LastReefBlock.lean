import LastReefBase
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable (e:Edge a c m) (p:Rest a c m P)
include e p

theorem Rest.low (v:First a m j P) (o:safe j) (r:countR m P=3)
    (u:i<m-2) : ¬goodAt a c (play a m) P i := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo;unfold safe at o
  rw [play,pMove e p.f p.head p.pin u]
  rintro ⟨_,_,z,_,b,n,t⟩
  have z₀:¬z<j:=fun d=>v.none _ d b
  have z₁:¬j<z:=fun d=>n _ d v.pt
  unfold countR at r
  split at t <;> omega

theorem Rest.bad (v:First a m j P) (o:¬safe j) (r:countR m P=3) :
    ¬Loss a c (play a m) P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo;unfold safe at o
  intro h
  refine (recursion.mp h).2 ⟨_,(p.pair e v).mpr ?_⟩
  split <;> omega

theorem Rest.jBlock (r:countR m P=3) : ¬goodAt a c (play a m) P (a-1) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  let Q:=cut a c P (a-1)
  intro z
  have d:=(takeJ e p.head).mp (recursion.mp z.2).1
  have l:∀ i,i<m-2→Q i:=fun i w=>⟨p.head _ w,by unfold D;omega⟩
  have t:lone a m Q:=⟨⟨d.1,by unfold D;omega⟩,fun j lo hi h=>d.2 j lo hi h.1⟩
  refine (recursion.mp z.2).2 ⟨1,(pOff e (P:=Q) (p.f.cutAt (by omega)) l
    (fun h=>h.2 (.inl rfl)) t (by omega) (by omega)).mpr ?_⟩
  rw [noWindow e (fun y h=>(p.cap _ h.1).imp_right And.left) (by omega)]
  have eq:countR m Q=countR m P:=popEq (fun _ l u=>and_iff_left (by unfold D;omega))
  unfold countR at eq r;omega

theorem Rest.rBlock (v:First a m j P) (o:safe j) (r:countR m P=3)
    (l:2*m-2≤x) (u:x<2*m+2) : ¬goodAt a c (play a m) P x := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo
  rintro ⟨h,d⟩
  have t:First a m j (cut a c P x):=⟨v.lo,⟨v.pt,by unfold D;omega⟩,fun i u h=>v.none _ u h.1⟩
  have w:countR m (cut a c P x)+1=countR m P:=popDrop l u h
    (fun _ l u=>and_congr_right fun _=>by unfold D;omega)
  refine (recursion.mp d).2 ⟨_,((p.step e l (by omega)).pair e t).mpr ?_⟩
  unfold safe at o; split <;> omega

#print axioms Rest.jBlock
#print axioms Rest.rBlock
end
end EvenG.LastFront.Reef
