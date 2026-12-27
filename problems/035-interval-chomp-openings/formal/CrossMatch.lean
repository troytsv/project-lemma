import CrossWide
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem wideMatch (s:Bounds a c k n) (f:Room a c (3*a) P)
    (q0:P (3*a)) (q1:P (3*a+1)) (sync : P (4*a) ↔ P (3*a+k+n))
    (cap:∀ z,P z → z≤4*a+n+1)
    (e:pop P (4*a+1) (4*a+n+2)%2=0) (d:Narrow.even a P)
    (stock:reserve a k n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction t:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    obtain ⟨j,l,u,_,q⟩:=stock 0
    have pair (x) (lo:3*a+1<x) (hi:x<4*a-1) (px:P x) : Answer a c P x (3*a+1) := by
      obtain ⟨i,il,iu,nx,r⟩:=stock x
      refine ⟨px,⟨q1,by unfold D;omega⟩,bareAny s
        (CrestPass.kept s.toSize f (by omega) (by omega))
        ⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
        (.inr ⟨fun v=>⟨⟨sync.mp v.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
              fun v=>⟨⟨sync.mpr v.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩)
        (Narrow.two (by omega) (by omega) (by omega) (by omega) px q1 (by omega) d c)
        ⟨i,il,iu,⟨r,by unfold D;omega⟩,by unfold D;omega⟩⟩
      intro z r
      have :=cap z r.1.1;have w:=r.2;unfold D at w;omega
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,h⟩
    by_cases lo:x≤3*a
    · exact lastLow s f q0 q1 ⟨j,l,u,q⟩ cap d _ lo ⟨p,h⟩
    by_cases hi:4*a<x
    · have :=cap x p
      obtain ⟨y,b,w,r,ne⟩:=popOther (by omega) (by omega) p e
      obtain ⟨low,_,sz⟩:=upperPair hi (by omega) (by omega) (by omega) p r ne.symm c
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine (recursion.mp h).2 ⟨_,⟨r,by unfold D;omega⟩,ih _ (t ▸ dec)
        (P:=duo a c P x y) (CrestPass.kept s.toSize f (by omega) (by omega))
        ((low _ (by omega)).mpr q0) ((low _ (by omega)).mpr q1)
        (by rw [low _ (by omega),low _ (by omega)];exact sync) (fun z v=>cap z v.1.1)
        ?_ ?_ ?_ rfl⟩
      · have :=sz _ _ (by omega) (by omega) b w (by omega);omega
      · unfold Narrow.even
        rw [popEq (P:=CrestPass.hole a (duo a c P x y)) (l:=1) (r:=a+1) (Q:=CrestPass.hole a P) (fun i _ u=>not_congr (low _ (by omega)))];exact d
      intro i
      obtain ⟨j,b,u,g,w⟩:=stock i
      exact ⟨j,b,u,g,(low _ (by omega)).mpr w⟩
    by_cases first:x=3*a+1
    · subst x;exact ((pair _ (by omega) (by omega) q).flip (by unfold D;omega)).reject ⟨p,h⟩
    by_cases early:x<4*a-1
    · exact (pair x (by omega) early p).reject ⟨p,h⟩
    obtain ⟨y,b,w,r,ne⟩ : ∃ y,4*a-1≤y ∧ y≤4*a ∧ P y ∧ x≠y := by
      by_cases z:x=4*a
      · subst x;exact ⟨_,by omega,by omega,sync.mp p,by omega⟩
      rw [show x=3*a+k+n by omega] at p
      exact ⟨_,by omega,by omega,sync.mpr p,by omega⟩
    have keep (z) (l:z≤4*a+n+1) (v:z≠x) (u:z≠y) : duo a c P x y z ↔ P z :=
      ⟨fun t=>t.1.1,fun q=>⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩⟩
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    refine (recursion.mp h).2 ⟨_,⟨r,by unfold D;omega⟩,ih _ (t ▸ dec)
      (P:=duo a c P x y) (CrestPass.kept s.toSize f (by omega) (by omega))
      ((keep _ (by omega) (by omega) (by omega)).mpr q0)
      ((keep _ (by omega) (by omega) (by omega)).mpr q1)
      (iff_of_false ?_ ?_) (fun z v=>cap z v.1.1) ?_
      (Narrow.two (by omega) (by omega) (by omega) (by omega) p r ne d c) ?_ rfl⟩
    · intro t;have :=t.1.2;have v:=t.2;unfold D at this v;omega
    · intro t;have :=t.1.2;have v:=t.2;unfold D at this v;omega
    · rw [popEq (Q:=P) (fun z l u=>keep _ (by omega) (by omega) (by omega))];exact e
    intro i
    obtain ⟨j,b,u,g,w⟩:=stock i
    exact ⟨j,b,u,g,(keep _ (by omega) (by omega) (by omega)).mpr w⟩

#print axioms wideMatch

end
end Screen.Coast.Cross
