import CoastPassParity
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


def reserve (a k n : Nat) (P : Board) :=
  ∀ t, ∃ j, n<j ∧ j≤k ∧ 3*a+j≠t ∧ P (3*a+j)

theorem sumPop (P : Board) (l r : Nat) :
    pop (fun z=>¬P z) l r + pop P l r = r-l := by
  induction r with
  | zero => simp [pop]
  | succ i ih =>
    simp only [pop]
    by_cases g : P i
    · rw [bit1 g,bit0 (show ¬¬P i from fun p=>p g)]
      split <;> omega
    rw [bit0 g,bit1 (show (fun z=>¬P z) i from g)]
    split <;> omega

theorem stock (sz : Bounds a c k n)
    (few : pop (CrestPass.hole a P) (n+1) (k+1) ≤ 2) : reserve a k n P := by
  have :=sz.l;have :=sz.w
  intro t
  apply Classical.byContradiction;intro g
  have m : pop (CrestPass.hole a P) (n+1) (k+1) +
      pop (fun z=>P (3*a+z)) (n+1) (k+1) = k+1-(n+1) :=
    sumPop (fun z=>P (3*a+z)) (n+1) (k+1)
  have q : pop (fun z=>P (3*a+z)) (n+1) (k+1)≤2 := by
    apply maxTwo (i:=t-3*a) (j:=t-3*a)
    intro z l u p
    have d : ¬3*a+z≠t := fun h=>g ⟨z,l,by omega,h,p⟩
    omega
  omega

theorem survive (sz : Bounds a c k n) (v : reserve a k n P) (x : Nat) (l : 3*a<x) (u : x≤4*a) :
    ∃ j, n<j ∧ j≤k ∧ duo a c P x (3*a+2) (3*a+j) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  obtain ⟨j,d,b,g,p⟩:=v x
  exact ⟨j,d,b,⟨p,by unfold D;omega⟩,by unfold D;omega⟩

theorem xAny (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1))
    (cap : ∀ y, P y → y≤4*a ∨ (4*a+2≤y ∧ y≤4*a+n))
    (e : pop P (4*a+2) (4*a+n+1)%2=0)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (v : reserve a k n P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    obtain ⟨j,l,u,_,q⟩:=v 0
    have b : ∃ j,n<j ∧ j≤k ∧ P (3*a+j) := ⟨j,l,u,q⟩
    have bound (y) (p : P y) : y≤4*a+n := by have :=cap y p;omega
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
        ((w _ (by omega)).mpr q0) ((w _ (by omega)).mpr q1)
        (fun z r=>cap z r.1.1) ?_ ?_ ?_ rfl
      · have :=t' (4*a+2) (4*a+n+1) (by omega) (by omega) g r' (by omega)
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

theorem xEven (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1))
    (cap : ∀ y, P y → y≤4*a ∨ (4*a+2≤y ∧ y≤4*a+n))
    (e : pop P (4*a+2) (4*a+n+1)%2=0)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (few : pop (CrestPass.hole a P) (n+1) (k+1) ≤ 2) :
    Loss a c off P := xAny sz f q0 q1 cap e d (stock sz few)

#print axioms xAny
#print axioms xEven
end
end Screen.Coast.Narrow
