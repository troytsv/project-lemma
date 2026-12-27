import NearLineMiddleFringeLedge
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Ledge.short (s : Size a c) (gl : Anchor.Gap.CenterLaw a c)
    (gh : Handles a c) (u : Ledge a c j P) (p : P (2*a+x)) (b : x<c-3) :
    won a c (cut a c P (2*a+x)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=(u.left _ (by omega) (by omega)).mp p
  let Q := duo a c P (2*a+x) (a+k a c)
  have near (z : Nat) (l : a≤z) (r : z<2*a) : Q z ↔ z≠a+k a c := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ l r)];omega
  have far (z : Nat) (l : 2*a≤z) (r : z<2*a+k a c) : Q z ↔ z≠2*a+j ∧ z≠2*a+x := by
    unfold Q;rw [duoBefore (by omega) (by omega),u.left _ l r];omega
  have top (z : Nat) (t : Q z) : z<2*a+k a c := by
    have := t.2;unfold D at *
    by_cases h : z<3*a
    · omega
    have := u.limit _ t.1.1;omega
  have n (t : Nat) (l : c-2≤t) (r : t≤k a c) : T a Q t%2=0 ∨ t%2=1 := by
    have m := popDrop (P:=fun z=>z≠2*a+j) (Q:=Q) (x:=2*a+x)
      (by omega : 2*a≤2*a+x) (by omega : 2*a+x<2*a+t) (by omega) (fun _ h r=>far _ h (by omega))
    have g : pop (fun z=>z≠2*a+j) (2*a) (2*a+t)+1=2*a+t-2*a :=
      cutCount (x:=2*a+j) (by omega) (by omega) (fun _ _ _=>Iff.rfl)
    unfold T;omega
  refine done (survives (u.row (a+k a c) (by omega) (by omega)) (by omega) (by omega))
    (show Loss a c off Q from ?_) 
  have f : Frame a c Q:=duoFrame u.toFrame (by omega) (by omega)
  by_cases j' : x=0
  · refine Anchor.Pen.evenSep s (Table.double s) ⟨f,fun z p=>by have := top _ p;omega,
      (near _ (by omega) (by omega)).mpr (by omega),fun h=>by have := (far _ (by omega) (by omega)).mp h;omega⟩
      ?_ ?_ ?_ ?_
    · have t : above a Q+1=2*a-a:=cutCount (x:=a+k a c) (by omega) (by omega) near
      omega
    · change T a Q (k a c)%2=0;have := n (k a c) (by omega) (by omega);omega
    · unfold F;rw [pop0 (by intro z l r p;have:=top _ p;omega)]
    rintro i h y ⟨_,q⟩;have := top _ q;omega

  have g (i : Nat) (b : i<c-2) : Q (2*a+i) ↔ i≠j ∧ i≠x := by
    rw [far _ (by omega) (by omega)];omega
  by_cases h:x<j ∧ x%2=0
  · apply EvenStop.loss s (r:=x) (l:=j)
    refine ⟨f,by omega,by omega,h.1,u.odd,by omega,near,?_⟩
    intro z w
    by_cases d:z<2*a+k a c
    · rw [far _ w d];omega
    exact iff_of_false (fun q=>d (top _ q)) (by omega)
  refine gl (l:=min j x) ⟨f,by omega,by omega,by omega,
    fun _ _=>(near _ (by omega) (by omega)).mpr (by omega),
    ?_,fun _ _ r=>near _ (by omega) r,fun _ _=>(g _ (by omega)).mpr (by omega),
    ?_,by have := n (c-2) (by omega) (by omega);omega,
    fun _=>(g _ (by omega)).mpr (by omega),?_,top⟩ ?_
  · intro z h r m;rw [near _ (by omega) (by omega),near _ (by omega) (by omega)];omega
  · rw [g _ (by omega)];omega
  · intro z h r m;rw [far _ (by omega) (by omega),far _ (by omega) (by omega)];omega
  intro e
  refine gh (x:=j) (by omega) (by omega) ?_
  intro i d;rw [g _ d];omega

#print axioms Ledge.short

end
end NearPass.Index
