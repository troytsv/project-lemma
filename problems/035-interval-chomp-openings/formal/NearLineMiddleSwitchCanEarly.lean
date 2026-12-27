import NearLineMiddleSwitchCanMoves
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor Two
variable {R : Board} {p u e : Nat}
set_option maxHeartbeats 1800000
theorem Awning.zeroReply (s : Size a c) (u : Awning a c l P) (t : 2≤i) (v : i<c-2)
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
  intro z h;have :=u.limit _ h.1.1;have d:=h.2;have y:=h.1.2;unfold D at d y;omega

theorem Awning.afterOdd (s : Size a c) (u : Awning a c l P)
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

theorem Awning.early (s : Size a c) (u : Awning a c l P) (d : 2≤i) (v : i<l)
    (o : i%2=0) (e : F a c (cut a c P (a+i))%2=0) :
    won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have f : Fold.Burst a c i P := ⟨u.toFrame,.inl (fun _ _ _=>u.row _ (by omega) (by omega)),d,
    by omega,o,fun _ j _=>u.row _ j (by omega),
    fun _ j _=>(u.left _ j (by omega)).mpr (by omega),e⟩
  intro w
  apply f.pass s _ ⟨u.row _ (by omega) (by omega),w⟩
  by_cases h:P (3*a+(i-1))
  · exact .inl ⟨h,fun z b _ m=>u.strip _ b (by omega) m⟩
  refine .inr ⟨3*a+(i-2),by omega,by omega,by omega,
    fun z b _ m=>u.strip _ b (by omega) m,?_,?_⟩
  · intro q; apply h
    rw [show 3*a+(i-1)=3*a+(i-2)+1 by omega]
    exact (u.strip _ (by omega) (by omega) (by omega)).mp q
  intro z j t;omega
theorem Awning.down (s : Size a c) (u : Awning a c l P) (p : duo a c P (a+i) (a+j) z)
    (v : i<c-2) : z<3*a+(l-1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have n:=p.1.2;have :=u.limit _ p.1.1;unfold D at n;omega

theorem Awning.past (s : Size a c) (sw : Hinge.GuardedLaw a c) (u : Awning a c l P)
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
      fun p=>False.elim (u.gap p.1.1),?_⟩)⟩ (Hinge.Neutral.paired s center)
  · intro z b r e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · rw [col _ (by omega) (by omega)];omega
  · intro z b r e;rw [col _ (by omega) (by omega),col _ (by omega) (by omega)];omega
  · intro z b r e;unfold Q;rw [duoEq,duoEq,u.strip _ b r e];unfold D
    exact and_congr_right (fun _=>by omega)
  intro z b r;rw [col _ (by omega) r];omega

theorem Awning.allB (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (u : Awning a c l P)
    (v : i<a) : won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  by_cases top : i=a-1
  · rw [show a+i=2*a-1 by omega]
    have g := u.lastB s;exact done g.1 g.2
  by_cases p : i=a-2
  · rw [show a+i=2*a-2 by omega]
    have g:=(u.pen s ((u.left (2*a+(c-3)) (by omega) (by omega)).mpr (by omega))
      (by omega) (by omega) (by intros;omega)).2
    exact done g.1 g.2
  by_cases hi:c-2≤i
  · exact u.high s sw hi (by omega)
  have n:=u.prefixC s (i:=i) (by omega)
  by_cases h:i=0 ∨ T a P i%2=1
  · have last:=u.row (2*a-1) (by omega) (by omega)
    apply LowC.hitLow s (lowLaw s) u.toFrame (u.small s) (by omega) (Guarded.lastH s last) last (by omega)
      (u.row _ (by omega) (by omega)) (u.row _ (by omega) (by omega))
      ((u.left _ (by omega) (by omega)).mpr (by omega)) (by omega)
  have d:2≤i:=by split at n <;> omega
  by_cases e:F a c (cut a c P (a+i))%2=0
  · split at n
    · exact u.past s sw (by omega) (by omega) (by omega) e
    exact u.early s d (by omega) (by omega) e
  exact u.afterOdd s d (by omega) (by omega) (by omega)


#print axioms Awning.allB
end
end NearPass.Index
