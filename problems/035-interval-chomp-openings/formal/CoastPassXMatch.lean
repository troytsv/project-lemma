import CoastPassXEven
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
theorem xMatchAny (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (same : P (4*a) ↔ P (3*a+k+n))
    (cap : ∀ y, P y → y≤4*a ∨ (4*a+1≤y ∧ y≤4*a+n))
    (e : pop P (4*a+1) (4*a+n+1)%2=0)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (v : reserve a k n P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    obtain ⟨j,l,u,_,q⟩:=v 0
    have b : ∃ j,n<j ∧ j≤k ∧ P (3*a+j) := ⟨j,l,u,q⟩
    have bound (y) (p : P y) : y≤4*a+n := by have :=cap y p;omega
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,h⟩
    by_cases t₀ : x≤3*a
    · exact localLow sz f q0 q1 b bound d x t₀ ⟨p,h⟩
    by_cases t₁ : 4*a<x
    · have r:=cap x p
      obtain ⟨z,g,r',pz,u₀⟩:=popOther (by omega) (by omega) p e
      obtain ⟨w,_,t'⟩:=upperPair t₁ (by omega) (by omega) (by omega) p pz (Ne.symm u₀) c
      have dec := size_down (Q:=duo a c P x z) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      apply (recursion.mp h).2
      refine ⟨z,⟨pz,by unfold D;omega⟩,?_⟩
      change Loss a c off (duo a c P x z)
      refine ih _ (t ▸ dec) (CrestPass.kept sz.toSize f (by omega) (by omega))
        ((w _ (by omega)).mpr q0) ((w _ (by omega)).mpr q1) (by rw [w _ (by omega),w _ (by omega)];exact same)
        (fun z r=>cap z r.1.1) ?_ ?_ ?_ rfl
      · have :=t' (4*a+1) (4*a+n+1) (by omega) (by omega) g r' (by omega)
        omega
      · rw [popEq (Q:=CrestPass.hole a P)]
        · exact d
        intro i l u; unfold CrestPass.hole;rw [w _ (by omega)]
      intro i
      obtain ⟨p',t₁,t₂,t₃,t₄⟩:=v i
      exact ⟨p',t₁,t₂,t₃,(w _ (by omega)).mpr t₄⟩
    by_cases r : x≤3*a+1
    · have g : Room a c (3*a) (trim a P) := by
        refine ⟨⟨⟨fun x p=>f.ok.1 _ p.1,?_⟩,fun x l u=>⟨f.gen _ l u,by omega⟩⟩,
          fun x l u=>⟨f.haveAt _ l u,by omega⟩⟩
        rintro y ⟨p,t⟩ z w d e
        exact ⟨f.ok.2 y p z w d e,by omega⟩
      have w : Loss a c off (trim a P) := by
        refine bareAny sz g ⟨q0,by omega⟩ (fun _ p=>p.2) (.inl ⟨q1,by omega⟩) ?_
          ⟨j,l,u,q,by omega⟩
        rw [popEq (Q:=CrestPass.hole a P)]
        · exact d
        intro i l u; unfold CrestPass.hole trim;rw [and_iff_left (by omega)]
      have v : cut a c P x=cut a c (trim a P) x := by
        funext z;apply propext
        refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
        have d:=p.2;unfold D at d;have :=cap z p.1;omega
      exact (recursion.mp w).2 ⟨x,⟨p,by omega⟩,by rwa [←v]⟩
    by_cases top : 3*a+k+n≤x
    · obtain ⟨y,u,v',py,d'⟩ : ∃ y, 3*a+k+n≤y ∧ y≤4*a ∧ P y ∧ x≠y := by
        by_cases r : x=4*a
        · subst x;exact ⟨_,Nat.le_refl _,by omega,same.mp p,by omega⟩
        rw [show x=3*a+k+n by omega] at p
        exact ⟨_,by omega,Nat.le_refl _,same.mpr p,by omega⟩
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      have w (z) (l : z≤4*a+n) (a' : z≠x) (b' : z≠y) : duo a c P x y z ↔ P z :=
        ⟨fun t=>t.1.1,fun q=>⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩⟩
      apply (recursion.mp h).2
      refine ⟨y,⟨py,by unfold D;omega⟩,?_⟩
      change Loss a c off (duo a c P x y)
      refine ih _ (t ▸ dec) (CrestPass.kept sz.toSize f (by omega) (by omega))
        ((w _ (by omega) (by omega) (by omega)).mpr q0) ((w _ (by omega) (by omega) (by omega)).mpr q1)
        (iff_of_false ?_ ?_) (fun z r=>cap z r.1.1) ?_
        (two (by omega) (by omega) (by omega) (by omega) p py d' d c) ?_ rfl
      · intro g;have d:=g.1.2;have t:=g.2;unfold D at d t;omega
      · intro g;have d:=g.1.2;have t:=g.2;unfold D at d t;omega
      · rw [popEq (Q:=P)]
        · exact e
        intro z l u;exact w _ (by omega) (by omega) (by omega)
      intro y'
      obtain ⟨g,u₁,u₂,u₃,u₄⟩:=v y'
      exact ⟨g,u₁,u₂,u₃,(w _ (by omega) (by omega) (by omega)).mpr u₄⟩
    apply (recursion.mp h).2
    refine ⟨3*a+1,⟨q1,by unfold D;omega⟩,?_⟩
    obtain ⟨i,l,u,w,p₁⟩:=v x
    refine bareAny sz (CrestPass.kept sz.toSize f (by omega) (by omega))
      ⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
      (.inr ⟨fun v=>⟨⟨same.mp v.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
              fun v=>⟨⟨same.mpr v.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩)
      (two (by omega) (by omega) (by omega) (by omega) p q1 (by omega) d c)
      ⟨i,l,u,⟨p₁,by unfold D;omega⟩,by unfold D;omega⟩
    intro z h
    have :=cap z h.1.1;have g:=h.2;unfold D at g;omega

theorem xMatch (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (same : P (4*a) ↔ P (3*a+k+n))
    (cap : ∀ y, P y → y≤4*a ∨ (4*a+1≤y ∧ y≤4*a+n))
    (e : pop P (4*a+1) (4*a+n+1)%2=0)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (few : pop (CrestPass.hole a P) (n+1) (k+1) ≤ 2) :
    Loss a c off P := xMatchAny sz f q0 q1 same cap e d (stock sz few)

#print axioms xMatchAny
#print axioms xMatch
end
end Screen.Coast.Narrow
