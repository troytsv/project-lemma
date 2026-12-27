import NearLineMiddleSwitchCanHigh
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor Two
variable {R : Board} {p u e : Nat}
set_option maxHeartbeats 1800000
theorem Awning.short (s : Size a c) (gl : Anchor.Gap.CenterLaw a c)
    (gh : Handles a c) (u : Awning a c j P) (p : P (2*a+x)) (b : x<c-3) :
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

theorem Awning.pen (s : Size a c) (u : Awning a c l P)
    (p : P z) (b : 2*a+(c-3)≤z) (r : z<3*a-2)
    (clr : ∀ i, P i → 3*a+k a c+l≤i → z+a≤i) :
    pair a c P z (2*a-2) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have tail :=u.tail
  rw [NearRim.popAdd P (j:=3*a-2) (by omega) (by omega),pop0 (l:=3*a-2) (r:=3*a-1)
    (fun i d r=>by rw [show i=3*a-2 by omega];exact u.gap),Nat.add_zero] at tail
  let Q := duo a c P z (2*a-2)
  apply both p (u.row _ (by omega) (by omega)) (by omega) (by omega) (by omega)
  have same (i) (d : 2*a≤i) (v : i<3*a-2) : Q i ↔ P i ∧ i≠z := by
    unfold Q;rw [duoBefore (by omega) (by omega)]
    exact and_congr_right (fun _=>by omega)
  have sd : Pen.Seed a c l Q := by
    refine ⟨duoFrame u.toFrame (by omega) (by omega),by omega,by omega,u.odd,?_,?_⟩
    · intro i v
      unfold Q;rw [duoBefore (by omega) (by omega)]
      exact and_iff_right (u.row _ (by omega) (by omega)) |>.trans (and_iff_right (by omega))
    intro i v;rw [same _ (by omega) (by omega),u.left _ (by omega) (by omega)];omega
  have cap (i) (q : Q i) : i<3*a-2 := by
    have e:=q.1.2;have d:=q.2;unfold D at e d
    have :=u.limit _ q.1.1;have :=clr _ q.1.1;omega
  have top : Q (2*a+k a c+1) → Q (3*a-4) → Q (3*a-5) := fun _ y=>
    False.elim (u.stop y.1.1)
  have even : pop Q (2*a+(c-3)) (3*a-2)%2=0 := by
    have n : pop Q (2*a+(c-3)) (3*a-2)+1=pop P (2*a+(c-3)) (3*a-2) :=
      popDrop b r p (fun _ l v=>same _ (by omega) v)
    rw [NearRim.popAdd P (j:=2*a+k a c) (by omega) (by omega),
      popfull (r:=2*a+k a c) (fun i l v=>(u.left _ (by omega) v).mpr (by omega))] at n
    omega
  by_cases e : z=2*a+(c-2)
  · apply slideLoss (l:=l) (P:=Q) s _ u.lo u.hi
    exact ⟨sd,(same _ (by omega) (by omega)).mpr
      ⟨(u.left _ (by omega) (by omega)).mpr (by omega),by omega⟩,fun h=> h.1.2 (.inl e),
      (same _ (by omega) (by omega)).mpr ⟨(u.left _ (by omega) (by omega)).mpr (by omega),by omega⟩,
      even,top,cap⟩
  exact Pen.quiet s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s) (Table.double s) (Table.origin s) (l:=l) (P:=Q)
    ⟨sd,even,fun _=>(same _ (by omega) (by omega)).mpr
      ⟨(u.left _ (by omega) (by omega)).mpr (by omega),Ne.symm e⟩,top,cap⟩


#print axioms Awning.pen
end
end NearPass.Index
