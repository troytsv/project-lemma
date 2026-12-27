import CoastPassLinePlay
import CoastPassSimple
namespace Screen.Coast
open Interval Current.Wide.Arch Narrow Narrow.Shore
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 2000000

theorem middleLine (s : Bounds a c k n) (l : n≤j) (u : j≤a) :
    Line a c n (back a c 1 j (fun t=>j≠a ∧ t=0)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=back a c 1 j (fun t=>j≠a ∧ t=0)
  have eq (z) (v:2*a≤z) : R z ↔ z≤5*a ∧ z≠4*a+1 ∧ z≠4*a+j := by
    unfold R back
    rw [and_iff_right (prepared s _ v)]
    omega
  have ok : ∀ z,R z → Physical.Board a c z := by
    rintro z (p|p)
    · exact p.2.1
    exact prepared s z (by omega)
  have f : Room a c (3*a) R := by
    apply frontRoom s.region (by omega)
    refine ⟨ok,fun _ l w=>.inl ⟨by omega,w,by omega,by omega⟩,?_⟩
    intro y q z p d
    have hy : y≤5*a:=by unfold R back at q;omega
    unfold D at d
    by_cases w:z=y
    · exact w.symm ▸ q
    exact .inl ⟨by omega,p,by omega,by omega⟩
  change Line a c n R
  refine ⟨⟨f,fun _ l u=>(eq _ (by omega)).mpr (by omega),?_⟩,?_,?_⟩
  · intro z p;by_cases w:z≤4*a
    · exact .inl w
    rw [eq _ (by omega)] at p;omega
  · intro z l u e;rw [eq _ (by omega),eq _ (by omega)];omega
  have d:=popDrop (P:=fun _=>True) (Q:=R) (by omega : 4*a+2≤4*a+j)
    (by omega : 4*a+j<5*a+1) trivial (by intro z l u;rw [eq _ (by omega),true_and];omega)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at d
  have :=s.odd;omega

theorem middle (s : Bounds a c k n) (l : n≤j) (u : j≤a) :
    Loss a c off (back a c 1 j (fun t=>j≠a ∧ t=0)) :=
  (middleLine s l u).play s

theorem middleOnly (s : Bounds a c k n) (l : n≤j) (u : j<a) :
    Loss a c off (back a c 1 j (fun t=>t<1)) := by
  rw [show (fun t:Nat=>t<1)=(fun t=>j≠a ∧ t=0) by funext t;apply propext;omega]
  exact middle s l (by omega)

#print axioms middle
#print axioms middleOnly
end
end Screen.Coast
