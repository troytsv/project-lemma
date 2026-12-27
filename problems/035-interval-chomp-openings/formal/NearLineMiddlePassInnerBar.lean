import NearLineMiddlePassInnerEarly
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500



theorem InnerC.down (s : Size a c) (u : InnerC a c l P) (p : duo a c P (a+i) (a+j) z)
    (v : i<c-2) : z<3*a+(l-1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have n:=p.1.2;have :=u.limit _ p.1.1;unfold D at n;omega

theorem EvenC.past (s : Size a c) (sw : Hinge.GuardedLaw a c) (u : EvenC a c l P)
    (d : l<i) (v : i<c-2) (o : i%2=1) (e : F a c (cut a c P (a+i))%2=0) :
    won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (a+i) (a+(i-1))
  have row (z) (b : a≤z) (t : z<2*a) : Q z ↔ z≠a+i ∧ z≠a+(i-1) := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ b t)]
  have col (z) (t : 2*a≤z) (r : z<2*a+k a c) : Q z ↔ z<2*a+(i-1) ∧ z≠2*a+l :=by
    unfold Q;rw [duoEq,u.left _ t r];unfold D;omega
  have center : pairs Q (a+(c-2)) (a+2*(c-1)) := by
    intro z b r e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  have ei : far a c Q=F a c (cut a c P (a+i)):=by
    apply popEq
    intro z j r;unfold Q;rw [duoEq];unfold cut D
    exact and_congr_right (fun _=>by omega)
  apply done (survives (u.row (a+(i-1)) (by omega) (by omega)) (by omega) (by omega))
  refine sw (P:=Q) (r:=l) ⟨duoFrame u.toFrame (by omega) (by omega),
      by omega,u.odd,by omega,fun _ _=>(row _ (by omega) (by omega)).mpr (by omega),
      ?_,fun _ _ _=>(row _ (by omega) (by omega)).mpr (by omega),center.even (by omega),
      fun _ _=>(col _ (by omega) (by omega)).mpr (by omega),?_,?_,?_,
      fun _ p=>u.down s p v,.inr (.inr ⟨⟨i,v,fun p=>p.1.2 (.inl rfl)⟩,ei.symm ▸ e,
      fun p=>False.elim (u.gap _ (by omega) (by omega) p.1.1),?_⟩)⟩ (Hinge.Neutral.paired s center)
  · intro z b r e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · rw [col _ (by omega) (by omega)];omega
  · intro z b r e;rw [col _ (by omega) (by omega),col _ (by omega) (by omega)];omega
  · intro z b r e;unfold Q;rw [duoEq,duoEq,u.aligned s _ b r e];unfold D
    exact and_congr_right (fun _=>by omega)
  intro z b r;rw [col _ (by omega) r];omega

theorem OddC.past (s : Size a c) (bl : BarsLaw a c) (u : OddC a c l h P)
    (d : l<i) (v : i<c-2) (o : i%2=1) (e : F a c (cut a c P (a+i))%2=0) :
    won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=u.near;have :=u.even;have :=u.top
  let Q:=duo a c P (a+i) (a+l)
  have col (z) (j : 2*a+k a c≤z) (r : z<3*a) : Q z ↔ P z ∧ 2*a+k a c+i≤z :=by
    unfold Q;rw [duoEq];unfold D
    exact and_congr_right (fun _=>by omega)
  have ei : far a c Q=F a c (cut a c P (a+i)):=by
    apply popEq
    intro z j r;unfold Q;rw [duoEq];unfold cut D
    exact and_congr_right (fun _=>by omega)
  have stop (z) (p : Q z) (r : z<3*a) : z<3*a-5 := by
    by_cases w : z=3*a-5
    · exact False.elim (u.stop (w ▸ p.1.1))
    exact Nat.lt_of_not_ge (fun g=>u.gap _ (by omega) r p.1.1)
  have block : pairs Q (2*a+k a c+(i+1)) (3*a-5) := by
    intro z b r t
    rw [col _ (by omega) (by omega),col _ (by omega) (by omega)]
    by_cases x:z<2*a+k a c+h
    · rw [and_iff_right (u.head _ (by omega) x),and_iff_right (u.head _ (by omega) (by omega))];omega
    rw [u.rest _ (by omega) r (by omega)]
    exact and_congr_right (fun _=>by omega)
  have absent : ¬Q (2*a+k a c+i) := by
    intro p
    have :=stop _ p (by omega)
    have :=block.even (by omega)
    unfold Anchor.far at ei
    rw [Gap.add _ (j:=2*a+k a c+i) (by omega) (by omega),
      pop0 (l:=2*a+k a c) (r:=2*a+k a c+i)
        (by intro z l h;rw [col _ l (by omega)];omega),Nat.zero_add,
      Gap.add _ (j:=2*a+k a c+(i+1)) (by omega) (by omega),
      popfull (r:=2*a+k a c+(i+1)) (by intro z l h;rw [show z=2*a+k a c+i by omega];exact p),
      Gap.add _ (j:=3*a-5) (by omega) (by omega),
      pop0 (l:=3*a-5) (by intro z j r p;have :=stop _ p r;omega)] at ei
    omega
  apply done (survives (u.row (a+l) (by omega) (by omega)) (by omega) (by omega))
  refine bl (P:=Q) (h:=l) (y:=i) ⟨duoFrame u.toFrame (by omega) (by omega),u.lo,u.odd,u.hi,
    d,o,v,?_,?_,?_,block,?_⟩
  · intro z b r;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ b r)];omega
  · intro z b r;unfold Q;rw [duoEq,u.left _ b r];unfold D;omega
  · intro z b r p; have :=(col _ b r).mp p
    exact ⟨by have : z≠2*a+k a c+i :=fun h=>absent (h ▸ p);omega,stop _ p r⟩
  intro z b
  refine ⟨fun p=>⟨by have : z≠3*a:=fun h=>u.empty (h ▸ p.1.1);omega,u.down s p v⟩,?_⟩
  exact fun h=>⟨⟨u.lower _ h.1 h.2,by unfold D;omega⟩,by unfold D;omega⟩

end
end NearPass.Index
