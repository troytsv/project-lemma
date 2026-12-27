import NearLineMiddleFringeBridge
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


namespace Bridge
open Hinge

theorem BridgePair.mid (s : Size a c) (u : BridgePair a c l w t P Q)
    (p : P (a+i)) (d : c-2≤i) (v : i<c-1+w) (h : i<t → i%2=1) :
    Answer a c (Side a c l w) (cut a c Q (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.ref.near;have :=u.ref.below;have :=u.ref.lt;have :=u.ref.span;have :=u.ref.lo;have :=u.ref.odd;have :=u.ref.pair
  obtain ⟨j,pj,n,b,dj,ν,o,g⟩ : ∃ j,P (a+j) ∧ i≠j ∧ c-2≤j ∧ j<c-1+w ∧
      ∃ z,c-1≤z ∧ z%2=1 ∧ z≤t ∧ z≤i ∧ z≤j ∧ (z=t ∨ z=i ∨ z=j) :=by
    by_cases q:i<t
    · have :=h q
      exact ⟨i+1,u.ref.start _ (by omega),by omega,by omega,by omega,
        i,by omega,by omega,by omega⟩
    obtain ⟨z,j,r,q,ne⟩:=popOther (by omega) (by omega) p (u.ref.gaps s)
    obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    exact ⟨m,q,by omega,by omega,by omega,t,by omega,by omega,by omega⟩
  have q:=(u.atB (by omega)).mpr pj
  exact .inr ⟨_,survives q (by omega) (by omega),
    u.still (u.ref.retain s p pj n o g.1 g.2 v dj) (by omega) (by omega)
      (by unfold D;omega) (by unfold D;omega)⟩

theorem BridgePair.keepD (s : Size a c) (u : BridgePair a c l w t P Q)
    (b : 3*a+(w+2)≤y) (_v : y+1<3*a+(l-1)) (m : y%2=(3*a+(w+2))%2) :
    Panel a c l w t (duo a c P y (y+1)) := by
  have f:=u.ref
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.ref.near;have :=u.ref.below;have :=u.ref.lt;have :=u.ref.span;have :=u.ref.lo;have :=u.ref.rem;have :=u.ref.pair
  let R:=duo a c P y (y+1)
  change Panel a c l w t R
  have same (z : Nat) (h : z<y) : R z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.lt,f.lo,f.hi,f.odd,
     fun i h=>(same _ (by omega)).mpr (f.low _ h),
     fun i h v=>(same _ (by omega)).mpr (f.full _ h v),?_ ,
     fun z b' h=>(same _ (by omega)).trans (f.right _ b' h),
     fun z j p=>f.fourth _ j p.1.1,f.rem,(same _ (by omega)).mpr f.top,f.span,
     fun i h=>(same _ (by have := f.hi;omega)).mpr (f.start _ h),
     fun i h v=>(same _ (by omega)).mpr (f.post _ h v),fun p=>f.hole p.1.1,
     f.near,f.pair,f.below,f.aligned.drop (i:=y) (by omega) ?_ m⟩
  · unfold above;rw [popEq (Q:=P) (fun _ _ _=>same _ (by omega))];exact f.even
  intro z h g;unfold R;rw [duoBefore (by omega) (by omega)]


theorem BridgePair.right (s : Size a c) (u : BridgePair a c l w t P Q)
    (p : Q x) (j : 3*a≤x) (d : x≠3*a+w+1) :
    Answer a c (Side a c l w) (cut a c Q x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.ref.near;have :=u.ref.below;have :=u.ref.lt;have :=u.ref.span;have :=u.ref.lo;have :=u.ref.rem;have :=u.ref.pair
  have h : x≠3*a+w:=fun e=>u.lo (e ▸ p)
  have f:=(u.eq _ h d).mp p
  have :=u.ref.fourth _ j f
  obtain ⟨y,b,v,m,q,r,e⟩:=u.ref.aligned.mate f (by omega) (by omega) (by omega)
  exact Anchor.again ((u.eq _ (by omega) (by omega)).mpr q) ((u.eq _ (by omega) (by omega)).mpr r)
    (by omega) (by omega) (by omega) e
    (u.still (u.keepD s b v m) (by omega) (by omega) (by unfold D;omega) (by unfold D;omega))

end Bridge

end
end NearPass.Index
