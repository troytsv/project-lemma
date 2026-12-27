import NearLineMiddlePassInnerHigh
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem InnerC.zeroReply (s : Size a c) (u : InnerC a c l P) (t : 2≤i) (v : i<c-2)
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

theorem InnerC.afterOdd (s : Size a c) (u : InnerC a c l P)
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

theorem OddC.early (s : Size a c) (u : OddC a c l h P) (d : 2≤i) (v : i<l) (o : i%2=0)
    (e : F a c (cut a c P (a+i))%2=0) :
    won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (a+i) (a+(i-1))
  have b (z) (j:a≤z) (r:z<2*a) : Q z ↔ z≠a+i ∧ z≠a+(i-1):=by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ j r)]
  have g (z) (j:2*a≤z) (r:z<2*a+k a c) : Q z ↔ z<2*a+(i-1):=by
    unfold Q;rw [duoEq,u.left _ j (by omega)];unfold D;omega
  have m (z) (j:3*a≤z) : Q z ↔ 3*a+1≤z ∧ z<3*a+(i-1):=by
    unfold Q;rw [duoEq];unfold D
    exact ⟨fun t=>by have n:=t.2;have : z≠3*a:=fun he=>u.empty (he ▸ t.1);omega,
      fun t=>⟨u.lower _ (by omega) (by omega),by omega,by omega⟩⟩
  have ei : F a c Q=F a c (cut a c P (a+i)):=by
    apply popEq
    intro z j r;unfold Q;rw [duoEq];unfold cut D
    exact and_congr_right (fun _=>by omega)
  rw [←ei] at e
  apply done (survives (u.row (a+(i-1)) (by omega) (by omega)) (by omega) (by omega))
  refine Table.shifted s (P:=Q) (duoFrame u.toFrame (by omega) (by omega))
    ((b _ (by omega) (by omega)).mpr (by omega)) ?_
    (fun _ _ _=>(b _ (by omega) (by omega)).mpr (by omega))
    ((g _ (by omega) (by omega)).mpr (by omega)) ?_
    (fun _ _ _=>by rw [g _ (by omega) (by omega)];omega) (by omega) ?_
    (fun p=>u.empty p.1.1) ?_ (fun _ q=>by have :=q.1.2;unfold D at this;omega)
  · intro z j r h;rw [b _ (by omega) (by omega),b _ (by omega) (by omega)];omega
  · intro z j r h;rw [g _ (by omega) (by omega),g _ (by omega) (by omega)];omega
  · intro z y l p r q;have :=(g _ (by omega) (by omega)).mp p
    have :=q.1.2;unfold D at this;omega
  intro z j r h;rw [m _ (by omega),m _ (by omega)];omega

theorem EvenC.aligned (s : Size a c) (u : EvenC a c l P) :
    pairs P (3*a) (3*a+(l-1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  intro z b d e
  by_cases h:z=3*a
  · subst z;exact iff_of_false u.empty u.first
  exact u.strip _ (by omega) d (by omega)

theorem EvenC.early (s : Size a c) (u : EvenC a c l P) (d : 2≤i) (v : i<l)
    (o : i%2=0) (e : F a c (cut a c P (a+i))%2=0) :
    won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have f : Fold.Burst a c i P := ⟨u.toFrame,.inl (fun _ _ _=>u.row _ (by omega) (by omega)),d,
    by omega,o,fun _ j _=>u.row _ j (by omega),
    fun _ j _=>(u.left _ j (by omega)).mpr (by omega),e⟩
  intro w
  apply f.pass s _ ⟨u.row _ (by omega) (by omega),w⟩
  by_cases h:P (3*a+(i-1))
  · exact .inl ⟨h,fun z b _ m=>u.aligned s _ b (by omega) m⟩
  refine .inr ⟨3*a+(i-2),by omega,by omega,by omega,
    fun z b _ m=>u.aligned s _ b (by omega) m,?_,?_⟩
  · intro q; apply h
    rw [show 3*a+(i-1)=3*a+(i-2)+1 by omega]
    exact (u.aligned s _ (by omega) (by omega) (by omega)).mp q
  intro z j t;omega

end
end NearPass.Index
