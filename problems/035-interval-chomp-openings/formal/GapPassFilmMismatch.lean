import GapPassFilmSides
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem center (sz : Bounds a c k n) (h : Sides a c k n P)
    (p : P x) (l : 3*a+1<x) (u : x≤4*a)
    (g : x≤3*a+2 ∨ (∀ t, 4*a+2≤t → t≤4*a+n → P t → ¬D a c x t)) :
    ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  obtain ⟨j,b,r,z⟩ : ∃ j, n<j ∧ j≤k ∧ x≠3*a+j := by
    by_cases m : x=3*a+(n+1)
    · exact ⟨n+2,by omega,by omega,by omega⟩
    exact ⟨n+1,by omega,by omega,m⟩
  let T:=duo a c P x (3*a+j)
  refine Answer.reject (y:=3*a+j) ⟨p,⟨h.v _ b r,by unfold D;omega⟩,
    xEven sz (P:=T) (CrestPass.kept sz.toSize h.f (by omega) (by omega))
      ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩ ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩
      ?_ ?_ (Narrow.two (by omega) u (by omega) (by omega) p (h.v _ b r) z h.d c) ?_⟩
  · intro z v;have :=h.cap z v.1.1;unfold segment at this;have :=v.2;unfold D at this;omega
  · rcases g with g|g
    · rw [pop0 (by intro z l r v;exact v.1.2 (by unfold D;omega))]
    rw [popEq (Q:=P)]
    · exact h.e
    exact fun z l r=>⟨fun v=>v.1.1,fun v=>⟨⟨v,g _ l (by omega) v⟩,by unfold D;omega⟩⟩
  apply maxTwo (i:=x-3*a) (j:=j)
  intro y l r v;apply Classical.byContradiction;intro e
  exact v ⟨⟨h.v _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Sides.loss (sz : Bounds a c k n) (h : Sides a c k n P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    have recur {y} (u : x<5*a) (q : cut a c P x y) (g : Sides a c k n (duo a c P x y)) : False := by
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) u
      exact (recursion.mp d).2 ⟨y,q,ih _ (t ▸ dec) g rfl⟩
    by_cases e : x≤3*a
    · exact allLow sz h.f h.q0 h.q1 (h.v _ (by omega) (by omega)) x e ⟨p,d⟩
    by_cases b:x=3*a+1
    · subst x;exact h.first sz ⟨p,d⟩
    rcases h.cap x p with w|r|r
    · by_cases v : x≤3*a+2
      · exact center sz h p (by omega) w (.inl v) ⟨p,d⟩
      by_cases q : ∃ z, 4*a+2≤z ∧ z≤4*a+n ∧ P z ∧ D a c x z
      · obtain ⟨z,l,u,t₁,t₂⟩:=q
        have g:=clip sz h p (by omega) w l u t₁ t₂
        exact recur (by omega) g.1 g.2
      exact center sz h p (by omega) w (.inr (fun z l u v r=>q ⟨z,l,u,v,r⟩)) ⟨p,d⟩
    · obtain ⟨y,l,u,q,g⟩:=popOther r.1 (by omega) p h.e
      exact recur (by omega) ⟨q,by unfold D;omega⟩ (removePair sz h p q (Ne.symm g) (.inl (by omega)))
    obtain ⟨y,l,u,q,g⟩:=popOther r.1 r.2 p h.g
    exact recur (by omega) ⟨q,by unfold D;omega⟩ (removePair sz h p q (Ne.symm g) (.inr (by omega)))



theorem merge (sz:Bounds a c k n) (f:Room a c (3*a) P)
    (q0:P (3*a)) (q1:P (3*a+1)) (cap:∀ z,P z → segment a k n z)
    (e:pop P (4*a+2) (4*a+n+1)%2=0) (o:pop P (4*a+k+1) (5*a)%2=0)
    (d:pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (v:∀ t,n<t → t≤k → P (3*a+t)) (g:∃ t,2≤t ∧ t≤n ∧ ¬P (3*a+t))
    (w:(P (4*a) ↔ P (3*a+k+n)) ∨ ¬P (4*a+(k+n))) : Loss a c off P:=by
  by_cases b:P (4*a) ↔ P (3*a+k+n)
  · exact bothEven sz f q0 q1 b cap e o d v g
  refine Sides.loss sz ⟨f,q0,q1,?_,w.resolve_left b,cap,e,o,d,v,g⟩
  exact ⟨fun h v=>b (iff_of_true h v),fun t=>Classical.byContradiction fun h=>b (iff_of_false h t)⟩
#print axioms merge
end
end Screen.DuoPass.Film
