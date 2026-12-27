import NearLineMiddleFringeRailEvenEnds
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Still.close (s : Size a c) (u : Still a c r P)
    (d:2≤i) (v:i<c-2) (b:c-2≤j) (t:j≤a-2) (p:P (a+i)) (q:P (a+j))
    (e:(min i r)%2=0) (roof : ∀ z,duo a c P (a+i) (a+j) z → z<3*a) :
    pair a c P (a+i) (a+j) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  let Q:=duo a c P (a+i) (a+j)
  have w:above a Q+2=above a P:=duoCount p q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have n:U a Q (c-2)+1=U a P (c-2):=by
    unfold U Q duo;rw [cPop (by omega) (by omega)];exact dPop (by omega) (by omega) (by omega) p
  have :=u.count;have :=u.short
  have front (z) (d:a≤z) (v:z<a+min i r) : Q z:=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.front _ d (by omega))
  have high (z) (d:a+k a c+min i r≤z) (v:z<2*a) : Q z ↔ z≠a+j:=by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.high _ (by omega) v)];omega
  have last:Q (2*a-1):=(high _ (by omega) (by omega)).mpr (by omega)
  apply both p q (by omega) (by omega) (by omega)
  apply anchor s (lowLaw s) (Table.highRule s) (common s).hall
    (P:=Q) (x:=min i r) (r:=min i r) (t:=c-2)
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),by omega,by omega,e,by omega,e,by omega,
    ?_,?_,?_⟩,by omega,by omega,by omega,last,by omega,Guarded.lastH s last,?_⟩
  · intro m;by_cases k:i<r
    · exact m.1.2 (.inl (by omega))
    exact u.gap ((show a+min i r=a+r by omega) ▸ m.1.1)
  · intro z b t o;exact iff_of_true (front _ b t) (front _ (by omega) (by omega))
  · intro z b
    by_cases g:z<3*a
    · unfold Q;rw [duoEq,u.row _ b g];unfold D;omega
    exact iff_of_false (fun m=>g (roof _ m)) (by omega)
  by_cases m:a+k a c+min i r≤a+j
  · have :H a c Q (min i r)+1=2*a-(a+k a c+min i r):=Spine.missingCount m (by omega) high
    omega
  unfold H;rw [popfull (fun z b v=>(high _ b v).mpr (by omega))];omega

theorem Still.early (s : Size a c) (u : Still a c r P)
    (d:2≤i) (v:i<c-2) (p:P (a+i)) (e:(min i r)%2=0) :
    won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  have q:=u.high (a+(2*(c-1)+1)) (by omega) (by omega)
  have g:=(u.close s d v (j:=2*(c-1)+1) (by omega) (by omega) p q e
    (fun z w=>by have :=u.roof _ w.1.1;have :=w.2;unfold D at this;omega)).1
  exact done g.1 g.2

theorem Still.late (s : Size a c) (u : Still a c r P)
    (b:c-2≤j) (t:j≤a-2) (q:P (a+j))
    (dry:∀ z,cut a c P (a+j) z → z<3*a) : won a c (cut a c P (a+j)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.even
  have p:=u.tail (a+(c-4)) (by omega) (by omega)
  have g:=(u.close s (i:=c-4) (by omega) (by omega) b t p q (by omega)
    (fun z w=>dry z ⟨w.1.1,w.2⟩)).2
  exact done g.1 g.2

end
end NearPass.Index
