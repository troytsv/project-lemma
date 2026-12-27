import NearLineMiddleFringeLedge
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Ledge.zeroReply (s : Size a c) (u : Ledge a c l P) (t : 2≤i) (v : i<a)
    (o : T a (cut a c P (a+i)) a%2=1) : won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have p:=u.row (a+i) (by omega) (by omega)
  have q:=(u.left (2*a) (by omega) (by omega)).mpr (by omega)
  let Q:=duo a c P (a+i) (2*a)
  have eb : above a Q+1=above a P := by
    have u:above a Q=above a (cut a c P (a+i)):=cPop (by omega) (by omega)
    rw [u];exact dPop (by omega) (by omega) (by omega) p
  have :=show above a P=a from by unfold above;rw [popfull u.row];omega
  have g : cut a c P (a+i) (2*a) :=survives q (by omega) (by omega)
  have ec : T a Q a+1=T a (cut a c P (a+i)) a := dPop (by omega) (by omega) (by omega) g
  apply done g
  refine oddFirst s (lowLaw s) (Table.highRule s) (P:=Q) (b:=1)
    (duoFrame u.toFrame (by omega) (by omega)) ?_
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ (by omega) (by omega)))
    (fun h=>h.2 (.inl rfl)) (by omega) (by omega) (by omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((u.left _ (by omega) (by omega)).mpr (by omega))) (fun z b p=>p.2 (.inl (by omega))) rfl
  intro z h;have :=u.limit _ h.1.1;have d:=h.2;unfold D at d;omega

theorem Ledge.last (s : Size a c) (u : Ledge a c l P) (t : a-2≤i) (v : i<a) :
    won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  apply u.zeroReply s (by omega) v
  have n : T a P (k a c)+1=2*a+k a c-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega)
      (fun z b d=>u.left _ b d)
  have m : T a (cut a c P (a+i)) a=pop P (2*a) (3*a-1) := by
    unfold T
    rw [NearRim.popAdd _ (j:=3*a-1) (by omega) (by omega),pop0 (l:=3*a-1)
      (by intro z b r h;have :=h.2;unfold D at this;omega),Nat.add_zero]
    apply popEq;intro z b d
    refine ⟨fun q=>q.1,fun q=>⟨q,?_⟩⟩
    have : z<3*a-4:=Nat.lt_of_not_ge (fun h=>u.gap _ h d q)
    unfold D;omega
  rw [m,NearRim.popAdd _ (j:=2*a+k a c) (by omega) (by omega)]
  have :=u.tail;unfold T at n;omega

theorem Ledge.afterOdd (s : Size a c) (u : Ledge a c l P)
    (d : 2≤i) (b : i<c-2) (n : T a P i%2=0) (o : F a c (cut a c P (a+i))%2=1) :
    won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  apply u.zeroReply s d (by omega)
  have e : Hall.L a c (cut a c P (a+i))=T a P i:=by
    unfold Hall.L T
    rw [NearRim.popAdd _ (j:=2*a+i) (by omega) (by omega),
      pop0 (l:=2*a+i) (by intro z h t p;have :=p.2;unfold D at this;omega),Nat.add_zero]
    apply popEq;intro z h r;exact and_iff_left (by unfold D;omega)
  rw [counts s,e];omega

#print axioms Ledge.last

end
end NearPass.Index
