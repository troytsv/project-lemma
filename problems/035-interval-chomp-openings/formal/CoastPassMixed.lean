import CoastPassMixedLaw
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem Mixed.start (sz : Bounds a c k n) (lift : NoX a c k n) (h : Mixed a c k n P)
    (l : 3*a<x) (r : x≤3*a+2) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  let R : Board:= fun y=>P y ∧ (y≤4*a ∨ 4*a+k<y)
  have f : Room a c (3*a) R := by
    refine ⟨⟨⟨fun x p=>h.f.ok.1 _ p.1,?_⟩,fun x l u=>⟨h.f.gen _ l u,.inl (by omega)⟩⟩,
      fun x l u=>⟨h.f.haveAt _ l u,.inl (by omega)⟩⟩
    rintro y ⟨p,t⟩ z w d e
    refine ⟨h.f.ok.2 y p z w d e,?_⟩
    have g:= (Gap.physicalD sz.region).mpr ⟨d,e⟩
    unfold D at g
    have b := h.cap _ p; unfold segment at b;omega
  have keep (z) (l : z≤4*a ∨ 4*a+k<z) : R z ↔ P z := and_iff_left l
  have v : Loss a c off R := by
    refine lift f ((keep _ (by omega)).mpr h.q0) ((keep _ (by omega)).mpr h.q1)
      (fun z l u=>(keep _ (by omega)).mpr (h.v z l u)) ?_ ?_ ?_ ?_
    · rw [popEq (Q:=CrestPass.hole a P)]
      · exact h.d
      intro i l u;unfold CrestPass.hole;rw [keep _ (by omega)]
    · intro x p u;have b:=h.cap x p.1;unfold segment at b;have :=p.2;omega
    · rw [popEq (Q:=P)]
      · exact h.g
      intro z l u;exact keep _ (by omega)
    obtain ⟨i,b,u,g⟩:=h.m
    exact ⟨i,b,u,fun p=>g p.1⟩
  rintro ⟨p,g⟩
  have eq : cut a c P x=cut a c R x := by
    funext y;apply propext
    exact ⟨fun q=>⟨⟨q.1,by have d:=q.2;have b:=h.cap _ q.1;unfold segment at b;unfold D at d;omega⟩,q.2⟩,fun q=>⟨q.1.1,q.2⟩⟩
  exact (recursion.mp v).2 ⟨x,(keep _ (by omega)).mpr p,by rwa [←eq]⟩

theorem Mixed.center (sz : Bounds a c k n) (h : Mixed a c k n P)
    (p : P x) (l : 3*a+2<x) (u : x≤4*a)
    (g : ∀ t, 4*a+2≤t → t≤4*a+n → P t → ¬D a c x t) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  obtain ⟨j,b,r,z⟩ : ∃ j, n<j ∧ j≤k ∧ x≠3*a+j := by
    by_cases m : x=3*a+(n+1)
    · exact ⟨n+2,by omega,by omega,by omega⟩
    exact ⟨n+1,by omega,by omega,m⟩
  let T:=duo a c P x (3*a+j)
  apply Answer.reject (y:=3*a+j)
  refine ⟨p,⟨h.v j b r,by unfold D;omega⟩,?_⟩
  change Loss a c off T
  refine xEven sz (CrestPass.kept sz.toSize h.f (by omega) (by omega))
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (two (by omega) u (by omega) (by omega) p (h.v j b r) z h.d c) ?_
  · intro y w;have g:=h.cap _ w.1.1;unfold segment at g;have v:=w.2;unfold D at v;omega
  · rw [popEq (Q:=P)]
    · exact h.e
    intro t i j
    exact ⟨fun q=>q.1.1,fun v=>⟨⟨v,g t i (by omega) v⟩,by unfold D;omega⟩⟩
  apply maxTwo (i:=x-3*a) (j:=j)
  intro y l u e
  apply Classical.byContradiction
  intro v
  exact e ⟨⟨h.v y l (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem combineFree (sz : Bounds a c k n) (lift : NoX a c k n) (h : Mixed a c k n P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    have recur {y} (u : x<5*a) (q : cut a c P x y) (g : Mixed a c k n (duo a c P x y)) : False := by
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) u
      exact (recursion.mp d).2 ⟨y,q,ih _ (t ▸ dec) g rfl⟩
    by_cases e : x≤3*a
    · exact allLow sz h.f h.q0 h.q1 (h.v _ (by omega) (by omega)) x e ⟨p,d⟩
    rcases h.cap x p with w|r|r
    · by_cases v : x≤3*a+2
      · exact h.start sz lift (by omega) v ⟨p,d⟩
      by_cases q : ∃ z, 4*a+2≤z ∧ z≤4*a+n ∧ P z ∧ D a c x z
      · obtain ⟨z,l,u,t₁,t₂⟩:=q
        have g:=Mixed.prune sz h p (by omega) w l u t₁ t₂
        exact recur (by omega) g.1 g.2
      exact h.center sz p (by omega) w (fun z l u v r=>q ⟨z,l,u,v,r⟩) ⟨p,d⟩
    · obtain ⟨y,l,u,q,g⟩:=popOther r.1 (by omega) p h.e
      exact recur (by omega) ⟨q,by unfold D;omega⟩ (Mixed.removeTwo sz h p q (Ne.symm g) (.inl (by omega)))
    obtain ⟨y,l,u,q,g⟩:=popOther r.1 r.2 p h.g
    exact recur (by omega) ⟨q,by unfold D;omega⟩ (Mixed.removeTwo sz h p q (Ne.symm g) (.inr (by omega)))

theorem bothFree (sz : Bounds a c k n) (lift : NoX a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1))
    (cap : ∀ y, P y → y≤4*a ∨ (4*a+2≤y ∧ y≤4*a+n) ∨ (4*a+k+1≤y ∧ y<5*a))
    (e : pop P (4*a+2) (4*a+n+1)%2=0)
    (g : pop P (4*a+k+1) (5*a)%2=0)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (v : ∀ i, n<i → i≤k → P (3*a+i))
    (m : ∃ i, 2≤i ∧ i≤n ∧ ¬P (3*a+i)) : Loss a c off P :=
  combineFree sz lift ⟨f,q0,q1,cap,e,g,d,v,m⟩

#print axioms bothFree
end
end Screen.Coast.Narrow
