import NearLineMiddlePassThirdEasy
namespace NearPass.Index
open Interval NearRim Band Hall Apex
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

theorem Three.guarded (s : Size a c) (f : Three a c P)
    (l : 2≤t) (h : t<c-2) (e : t≠3)
    (b : Q (2*a)) (q : Frame a c Q) (v : F a c Q%2=0)
    (m : ∀ z, a≤z → z<2*a → (Q z ↔ P z ∧ z≠a+t))
    (u : ∀ z, Q z → 2*a<z → P z ∧ z≠2*a+2 ∧ 2*a+k a c+t≤z) :
    Loss a c off Q := by
  have := s.width;have := s.offset
  apply Thin.works s (t:=t)
  refine ⟨q,l,e,h,?_,b,?_,v⟩
  · intro z j k;rw [m _ j k,f.row _ j k]
  intro z p r
  have g:=u _ p r
  have := f.fieldC _ (by omega) g.1;omega

theorem Three.matchTwo (s : Size a c) (f : Three a c P) (l : 2*a+k a c≤x) (p : P x) :
    pair a c P (a+2) x := by
  have := s.width;have := s.offset
  have ke : k a c=a+1-c := rfl
  have u := f.bound s _ p
  have h := f.fieldC _ (by omega) p
  have q : P (a+2) := f.hit (by omega) (by omega) (by omega)
  apply linked q p (by unfold D;omega) (by unfold D;omega)
  let Q := duo a c P (a+2) x
  have y : F a c (cut a c P (a+2))=F a c P := by
    apply popEq
    intro z j r
    exact ⟨And.left,fun p=>⟨p,by have := f.fieldC _ (by omega) p;unfold D;omega⟩⟩
  have b : F a c Q+1=F a c (cut a c P (a+2)) :=
    dPop (by omega) l u ⟨p,by unfold D;omega⟩
  have eo : F a c P%2=1 := f.odd
  apply f.guarded s (Q:=Q) (t:=2) (by omega) (by omega) (by omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.zero)
    (duoFrame f.toFrame (by omega) (by omega)) (by omega)
  · intro z j r;unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega)
  intro z v j;have := f.fieldC _ (by omega) v.1.1;have := v.1.2;unfold D at this;exact ⟨v.1.1,by omega⟩

theorem Three.lowEven (s : Size a c) (f : Three a c P) (l : 4≤t) (h : t<c-2)
    (v : F a c (cut a c P (a+t))%2=0) : Index.Quiet a c P (a+t) := by
  have := s.offset;have := s.width
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+t) (2*a+2)
  have m : F a c Q=F a c (cut a c P (a+t)) := cPop (by omega) (by omega)
  refine refute (y:=2*a+2) ⟨survives f.two (by omega) (by omega),?_⟩
  apply f.guarded s (Q:=Q) (t:=t) (by omega) h (by omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.zero)
    (duoFrame f.toFrame (by omega) (by omega)) (by omega)
  · intro z j r;unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega)
  intro z p j
  have := f.fieldC _ (by omega) p.1.1;have := p.1.2;have := p.2
  unfold D at *;exact ⟨p.1.1,by omega⟩

#print axioms Three.matchTwo

end
end NearPass.Index
