import NearLineMiddleFringeNickStop
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Nick.counts (s : Size a c) (u : Nick a c l P) :
    U a P (c-2)%2=1 ∧ above a P%2=1 ∧ T a P (c-2)%2=0 :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have t : pop P (2*a) (2*a+(c-3))+1=2*a+(c-3)-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega)
      (by intro z b r;rw [u.left _ b (by omega)];omega)
  have b : above a P +2=2*a-a :=Guarded.twoGaps (x:=a+(c-3)) (y:=a+(c-1))
    (by omega) (by omega) (by omega) u.row
  have d : U a P (c-2)+1=a+(c-2)-a:=Spine.missingCount (i:=a+(c-3)) (by omega)
    (by omega) (by intro z b r;rw [u.row _ b (by omega)];omega)
  unfold T;rw [NearRim.popAdd _ (j:=2*a+(c-3)) (by omega) (by omega),
    pop0 (l:=2*a+(c-3)) (by intro z b v;rw [u.left _ (by omega) (by omega)];omega)]
  omega

theorem Nick.two (s : Size a c) (u : Nick a c l P) : pair a c P (a+2) (3*a+1) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  obtain ⟨n,e,_⟩:=u.counts s
  have p:=(u.row (a+2) (by omega) (by omega)).mpr (by omega)
  have v : U a (duo a c P (a+2) (3*a+1)) (c-2)+1=U a P (c-2):=by
    unfold duo U;rw [cPop (by omega) (by omega)];exact dPop (by omega) (by omega) (by omega) p
  have w : above a (duo a c P (a+2) (3*a+1))+1=above a P:=by
    unfold duo above;rw [cPop (by omega) (by omega)];exact dPop (by omega) (by omega) (by omega) p
  have loss : Loss a c off (duo a c P (a+2) (3*a+1)) :=by
    refine nickCore s (duoFrame u.toFrame (by omega) (by omega)) (by omega) (by omega)
      (fun q=>q.1.2 (.inl rfl)) ?_ ?_
    · intro z b d;rw [duoBefore (by omega) (by omega),u.row _ (by omega) d];omega
    intro z b;rw [duoEq];unfold D
    by_cases d:z<3*a
    · rw [u.left _ b d];omega
    by_cases g:P z
    · simp only [g,true_and];have :=u.bound _ g;have :z≠3*a:=fun h=>u.none (h ▸ g);omega
    simp only [g,false_and];exact iff_of_false id (by omega)
  exact ⟨⟨⟨u.tip,by unfold D;omega⟩,loss⟩,⟨survives p (by omega) (by omega),
    by rw [←swapped] at loss;exact loss⟩⟩

theorem Nick.stop (s : Size a c) (u : Nick a c l P) (v:4≤i) (d:i<c-2) (p:P (a+i)) :
    won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have h:=(u.row (a+2) (by omega) (by omega)).mpr (by omega)
  obtain ⟨n,e,_⟩:=u.counts s
  have m : U a (duo a c P (a+i) (a+2)) (c-2)+2=U a P (c-2):=
    duoCount p h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have w : above a (duo a c P (a+i) (a+2))+2=above a P:=
    duoCount p h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  refine done (survives h (a:=a) (x:=a+i) (by omega) (by omega)) (Stop.loss s
    (P:=duo a c P (a+i) (a+2)) ⟨duoFrame u.toFrame (by omega) (by omega),?_,?_,fun q=>q.2 (.inl rfl),
      fun q=>((u.row _ (by omega) (by omega)).mp q.1.1).1 rfl,?_,?_,by omega,by omega⟩)
  · intro z b r;rw [duoBefore (by omega) (by omega),u.row _ b (by omega)];omega
  · rw [duoBefore (by omega) (by omega),u.row _ (by omega) (by omega)];omega
  · intro z b r;rw [duoBefore (by omega) (by omega),u.row _ (by omega) r];omega
  intro z b;rw [duoEq];unfold D
  by_cases t:z<3*a
  · rw [u.left _ b t];omega
  by_cases g:P z
  · simp only [g,true_and];have :=u.bound _ g;have :z≠3*a:=fun h=>u.none (h ▸ g);omega
  simp only [g,false_and]
  have :z≠3*a+1:=fun h=>g (h.symm ▸ u.tip);exact iff_of_false id (by omega)

theorem Nick.low (s : Size a c) (u : Nick a c l P) (v:i<c-2) (p:P (a+i)) :
    won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  by_cases b:i=0
  · subst i;exact nickFirst s u.toFrame
      (by intro z b d;rw [u.row _ b (by omega)];omega)
      (by intro z b d;rw [u.row _ (by omega) d];omega)
  by_cases t:i=2
  · subst i;have g:=(u.two s).1;exact done g.1 g.2
  by_cases j:4≤i
  · exact u.stop s j v p
  have g:=(nickNear s u.toFrame
    (by intro z q;by_cases d:2*a≤z ∧ z<3*a
        · have :=(u.left _ d.1 d.2).mp q;omega
        have :=u.bound _ q;omega)
    ((u.row _ (by omega) (by omega)).mpr (by omega))
    ((u.left _ (by omega) (by omega)).mpr (by omega)) (u.counts s).2.1 (by omega) v p
    (by unfold T;rw [popfull (by intro z h d;rw [u.left _ h (by omega)];omega)];omega)).1
  exact done g.1 g.2

end
end NearPass.Index
