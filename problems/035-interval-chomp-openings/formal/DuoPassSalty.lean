import CoastPassExitA
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}

theorem xPlus (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1))
    (cap : ∀ y, P y → y≤4*a ∨ (4*a+2≤y ∧ y≤4*a+k+1))
    (e : pop P (4*a+2) (4*a+k+1+1)%2=0)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (alive : ∀ i,i≤n → P (3*a+i)) (v : reserve a k n P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    obtain ⟨j,l,u,_,q⟩:=v 0
    have b : ∃ j,n<j ∧ j≤k ∧ P (3*a+j) := ⟨j,l,u,q⟩
    have bound (y) (p : P y) : y≤4*a+k+1 := by have :=cap y p;omega
    by_cases h : ∃ y, 4*a<y ∧ P y
    case neg =>
      exact bareAny sz f q0 (fun y p=>Nat.le_of_not_gt fun l=>h ⟨y,l,p⟩) (.inl q1) d b
    obtain ⟨y,hy,py⟩:=h
    have q2 : P (3*a+2) := by
      have :=cap y py
      have q:= (Gap.physicalD sz.region).mp (show D a c (3*a+2) y by unfold D;omega)
      exact f.ok.2 _ py _ (prepared sz _ (by omega)) q.1 q.2
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,h⟩
    by_cases t₀ : x≤3*a
    · by_cases u : x≤2*a+k ∨ x=3*a
      · exact lowD sz f q0 q1 x u ⟨p,h⟩
      obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k≤x)
      exact ((CoastPass.pairD sz.toSize sz.e f (by omega) (by omega)
        (fun j l=>alive j (by omega))).flip (by unfold D;omega)).reject ⟨p,h⟩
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
        ((w _ (by omega)).mpr q0) ((w _ (by omega)).mpr q1)
        (fun z r=>cap z r.1.1) ?_ ?_ (fun i g=>(w _ (by omega)).mpr (alive i g)) ?_ rfl
      · have :=t' (4*a+2) (4*a+k+1+1) (by omega) (by omega) g r' (by omega)
        omega
      · rw [popEq (Q:=CrestPass.hole a P)]
        · exact d
        intro i l u; unfold CrestPass.hole;rw [w _ (by omega)]
      intro i
      obtain ⟨p',t₁,t₂,t₃,t₄⟩:=v i
      exact ⟨p',t₁,t₂,t₃,(w _ (by omega)).mpr t₄⟩
    by_cases r : x≤3*a+2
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
    apply (recursion.mp h).2
    refine ⟨3*a+2,⟨q2,by unfold D;omega⟩,?_⟩
    refine bareAny sz (CrestPass.kept sz.toSize f (by omega) (by omega))
      ⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
      (.inl ⟨⟨q1,by unfold D;omega⟩,by unfold D;omega⟩)
      (two (by omega) (by omega) (by omega) (by omega) p q2 (by omega) d c)
      (survive sz v x (by omega) (by omega))
    intro z h
    have :=cap z h.1.1;have g:=h.2;unfold D at g;omega


#print axioms xPlus

end Shore
end
end Screen.Coast.Narrow


