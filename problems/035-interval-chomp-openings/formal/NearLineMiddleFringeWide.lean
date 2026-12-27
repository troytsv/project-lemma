import NearLineMiddleFringeLedge
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Ledge.wide (s : Size a c) (u : Ledge a c l P)
    (d : c-2≤i) (v : i≤k a c) (o : i%2=0) (b : 2*(c-1)≤j) (r : j≤a-3) (n : i<j) :
    pair a c P (a+i) (a+j) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (a+i) (a+j)
  have p:=u.row (a+i) (by omega) (by omega)
  have q:=u.row (a+j) (by omega) (by omega)
  have row (z) (b : a≤z) (t : z<2*a) : Q z ↔ z≠a+i ∧ z≠a+j := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ b t)]
  have col (z) (t : 2*a≤z) : Q z ↔ z<2*a+i ∧ z≠2*a+l :=by
    unfold Q;rw [duoEq];unfold D
    by_cases h:z<2*a+k a c
    · rw [u.left _ t h];omega
    exact iff_of_false (by rintro ⟨w,x⟩;have :=u.limit _ w;omega) (by omega)
  have e : above a Q+2=above a P:=duoCount p q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=show above a P=a from by unfold above;rw [popfull u.row];omega
  have nc : T a Q (c-2)+1=2*a+(c-2)-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega)
      (by intro z h v;rw [col _ h];omega)
  apply both p q (by omega) (by omega) (by omega)
  apply LowC.wideGood s (lowLaw s) (Table.highRule s) (common s).hall (Table.prot s) (P:=Q) (r:=l)
  refine ⟨duoFrame u.toFrame (by omega) (by omega),?_,by omega,by omega,u.odd,
    fun _ _=>(col _ (by omega)).mpr (by omega),?_,
    fun _ _=>(row _ (by omega) (by omega)).mpr (by omega),
    (row _ (by omega) (by omega)).mpr (by omega),
    (row _ (by omega) (by omega)).mpr (by omega),by omega,by omega,?_⟩
  · intro z p;by_cases h:2*a≤z
    · have :=(col _ h).mp p;omega
    omega
  · rw [col _ (by omega)];omega
  intro z b v e;rw [col _ (by omega),col _ (by omega)];omega

#print axioms Ledge.wide

end
end NearPass.Index
