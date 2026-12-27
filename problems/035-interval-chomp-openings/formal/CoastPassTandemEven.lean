import CoastPassTandem
namespace Screen.Coast.Narrow.Tandem
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem removeTwo (sz : Bounds a c k n) (h : Both a c k n P) (p : P x) (q : P y)
    (d : x≠y) (atX : (4*a+2≤x ∧ x≤4*a+n ∧ 4*a+2≤y ∧ y≤4*a+n) ∨
      (4*a+k+1≤x ∧ x<5*a+1 ∧ 4*a+k+1≤y ∧ y<5*a+1)) :
    Both a c k n (duo a c P x y) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  obtain ⟨w,b,g⟩:=upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q d c
  refine ⟨CrestPass.kept sz.toSize h.f (by omega) (by omega),(w _ (by omega)).mpr h.q0,
    (w _ (by omega)).mpr h.q1,?_,fun _ q=>h.cap _ q.1.1,?_,?_,?_,
    fun i l u=>(w _ (by omega)).mpr (h.v i l u),?_⟩
  · rw [w _ (by omega),w _ (by omega)];exact h.same
  · rcases atX with a'|a'
    · have :=g (4*a+2) (4*a+n+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have :=h.e;omega
    rw [popEq (Q:=P)]
    · exact h.e
    intro t l u;rw [b _ (by omega),and_iff_left (by omega : t≠x ∧ t≠y)]
  · rcases atX with a'|a'
    · rw [popEq (Q:=P)]
      · exact h.g
      intro t l u;rw [b _ u,and_iff_left (by omega : t≠x ∧ t≠y)]
    have :=g (4*a+k+1) (5*a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have :=h.g;omega
  · rw [popEq (Q:=CrestPass.hole a P)]
    · exact h.d
    intro i l u;unfold CrestPass.hole;rw [w _ (by omega)]
  obtain ⟨i,l,u,r⟩:=h.m
  exact ⟨i,l,u,fun w=>r w.1.1⟩

theorem prune (sz : Bounds a c k n) (h : Both a c k n P) (p : P x)
    (l : 3*a+2<x) (u : x≤4*a)
    (r : 4*a+2≤t) (w : t≤4*a+n) (q : P t) (b : D a c x t) :
    cut a c P x (3*a+2) ∧ Both a c k n (duo a c P x (3*a+2)) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  obtain ⟨i,li,ui,m⟩:=h.m
  have rel (z) (l : 2*a≤z) (y) (v : P y) (g : D a c z y) : P z := by
    have f:=(Gap.physicalD sz.region).mp g
    exact h.f.ok.2 _ v _ (prepared sz _ l) f.1 f.2
  have q2 := rel (3*a+2) (by omega) t q (by unfold D;omega)
  have tx : x<3*a+i := by
    unfold D at b
    apply Nat.lt_of_not_ge;intro p
    exact m (rel _ (by omega) t q (by unfold D;omega))
  have keep (z) (g : z≤4*a) (v : 3*a+i≤z) : duo a c P x (3*a+2) z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨⟨q2,by unfold D;omega⟩,CrestPass.kept sz.toSize h.f (by omega) (by omega),
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    ?_,fun _ r=>h.cap _ r.1.1,?_,?_,two (by omega) u (by omega) (by omega) p q2 (by omega) h.d c,
    fun j l u=>(keep _ (by omega) (by omega)).mpr (h.v j l u),i,li,ui,fun p=>m p.1.1⟩
  · rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)];exact h.same
  · rw [pop0 (by intro z l u p;exact p.2 (by unfold D;omega))]
  rw [popEq (Q:=P)]
  · exact h.g
  intro z l u
  refine ⟨fun q=>q.1.1,fun p=>?_⟩
  have : 4*a+k+i<z := by
    apply Nat.lt_of_not_ge;intro r
    exact m (rel _ (by omega) z p (by unfold D;omega))
  exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩

theorem combined (sz : Bounds a c k n) (h : Both a c k n P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  induction t : count P (5*a+1) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    have recur {y} (u : x<5*a+1) (q : cut a c P x y) (g : Both a c k n (duo a c P x y)) : False := by
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a+1) u
      exact (recursion.mp d).2 ⟨y,q,ih _ (t ▸ dec) g rfl⟩
    by_cases e : x≤3*a
    · exact allLow sz h.f h.q0 h.q1 (h.v _ (by omega) (by omega)) x e ⟨p,d⟩
    rcases h.cap x p with w|r|r
    · by_cases v : x≤3*a+2
      · exact centerReply sz h p (by omega) w (.inl v) ⟨p,d⟩
      by_cases q : ∃ z, 4*a+2≤z ∧ z≤4*a+n ∧ P z ∧ D a c x z
      · obtain ⟨z,l,u,t₁,t₂⟩:=q
        have g:=prune sz h p (by omega) w l u t₁ t₂
        exact recur (by omega) g.1 g.2
      exact centerReply sz h p (by omega) w (.inr (fun z l u v r=>q ⟨z,l,u,v,r⟩)) ⟨p,d⟩
    · obtain ⟨y,l,u,q,g⟩:=popOther r.1 (by omega) p h.e
      exact recur (by omega) ⟨q,by unfold D;omega⟩ (removeTwo sz h p q (Ne.symm g) (.inl (by omega)))
    obtain ⟨y,l,u,q,g⟩:=popOther r.1 r.2 p h.g
    exact recur (by omega) ⟨q,by unfold D;omega⟩ (removeTwo sz h p q (Ne.symm g) (.inr (by omega)))

theorem bothEven (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (same : P (4*a) ↔ P (3*a+k+n))
    (cap : ∀ y, P y → y≤4*a ∨ (4*a+2≤y ∧ y≤4*a+n) ∨ (4*a+k+1≤y ∧ y<5*a+1))
    (e : pop P (4*a+2) (4*a+n+1)%2=0)
    (g : pop P (4*a+k+1) (5*a+1)%2=0)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (v : ∀ i, n<i → i≤k → P (3*a+i))
    (m : ∃ i, 2≤i ∧ i≤n ∧ ¬P (3*a+i)) : Loss a c off P :=
  combined sz ⟨f,q0,q1,same,cap,e,g,d,v,m⟩


#print axioms bothEven
end
end Screen.Coast.Narrow.Tandem
