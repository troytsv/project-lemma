import NearLineMiddleFringeRailOddLow
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Tilt.mate (s : Size a c) (u : Tilt a c h r P) (v:i<r) (o:i%2=0) :
    EvenMate a c i P :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  let A : Board := fun j=>i≤j ∧ j<c-2 ∧ P (a+j) ∧ j%2=1
  let B : Board := fun j=>i≤j ∧ P (a+j) ∧ j%2=0
  have p:B i:=⟨Nat.le_refl _,u.front _ (by omega) (by omega),o⟩
  have choose : ∀ j,∃ w,A j → w<j ∧ B w ∧ ∀ z,w<z → z<j → ¬B z:=by
    intro j
    by_cases d:A j
    · have :=d.1;have :=d.2.2.2
      obtain ⟨w,_,g,p,k⟩:=Gap.popmax (show pop B i j≠0 from
        fun n=>popVoid n (by omega) (by omega) p)
      exact ⟨w,fun _=>⟨g,p,k⟩⟩
    exact ⟨0,fun q=>False.elim (d q)⟩
  let m:=fun j=>Classical.choose (choose j)
  have inj : ∀ j k,A j → A k → j<k → m j≠m k :=by
    intro j k d t z eq
    obtain ⟨f,_,_⟩:=Classical.choose_spec (choose j) d
    obtain ⟨_,_,n⟩:=Classical.choose_spec (choose k) t
    change Classical.choose (choose j)=Classical.choose (choose k) at eq
    obtain ⟨_,_,pj,oj⟩:=d
    obtain ⟨_,_,pk,ok⟩:=t
    by_cases b:j<h
    · apply n (j+1) (by omega) (by omega)
      exact ⟨by omega,by rw [←Nat.add_assoc];exact (u.shifted _ (by omega) (by omega) (by omega)).mp pj,by omega⟩
    have :k≠c-3:=fun e=>u.blank (e ▸ pk)
    apply n (k-1) (by omega) (by omega)
    refine ⟨by omega,?_,by omega⟩
    apply (u.aligned _ (by omega) (by omega) (by omega)).mpr
    rw [show a+(k-1)+1=a+k by omega];exact pk
  refine ⟨m,?_⟩
  intro j l t p e
  have z:A j:=⟨l,t,p,e⟩
  obtain ⟨g,⟨b,v,q⟩,_⟩:=Classical.choose_spec (choose j) z
  refine ⟨b,g,q,v,?_⟩
  intro k l t p e w
  have y:A k:=⟨l,t,p,e⟩
  rcases Nat.lt_trichotomy j k with b|b|b
  · exact False.elim (inj _ _ z y b w)
  · exact b
  exact False.elim (inj _ _ y z b w.symm)

theorem Tilt.evenC (s : Size a c) (u : Tilt a c h r P) (d:0<i) (v:i<r) (o:i%2=0) :
    won a c (cut a c P (2*a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  let b:=a+2*(c-1)+1
  have be:b=a+2*(c-1)+1:=rfl
  have q:=u.high b (by omega) (by omega)
  let Q:=duo a c P (2*a+i) b
  have row : ∀ z,2*a≤z → (Q z ↔ z<2*a+r ∧ z≠2*a+i) :=by
    intro z e;unfold Q;rw [duoEq];unfold D
    by_cases t:z<3*a
    · rw [u.row _ e t];omega
    exact iff_of_false (by rintro ⟨w,j⟩;have :=u.roof _ w;omega) (by omega)
  have eb:above a Q+1=above a P:=popDrop (by omega) (by omega) q (fun z b d=>by
    unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
  have ec:T a Q r+1=2*a+r-2*a:=Spine.missingCount (i:=2*a+i) (by omega) (by omega)
    (by intro z b d;rw [row _ b];omega)
  have :=u.count
  apply done (survives q (a:=a) (x:=2*a+i) (by omega) (by omega))
  refine (Table.prot s).even (P:=Q) (r:=i) (duoFrame u.toFrame (by omega) (by omega))
    ?_ d (by omega) o (fun _ _=>(row _ (by omega)).mpr (by omega)) (fun p=>p.1.2 (.inl rfl))
    ?_ (by omega) (fun _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (u.high _ (by omega) (by omega))) ?_
  · intro z p;by_cases e:2*a≤z
    · have :=(row _ e).mp p;omega
    omega
  · unfold T at ec ⊢;rw [NearRim.popAdd _ (j:=2*a+r) (by omega) (by omega),
      pop0 (l:=2*a+r) (by intro z b d;rw [row _ (by omega)];omega)];omega
  obtain ⟨g,m⟩:=u.mate s v o
  refine ⟨g,?_⟩
  intro j l w p t
  obtain ⟨b,d,e,z,n⟩:=m j l w p.1.1 t
  exact ⟨b,d,e,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr z,fun k b w p=>n k b w p.1.1⟩

end
end NearPass.Index
