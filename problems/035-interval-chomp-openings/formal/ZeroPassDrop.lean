import ZeroPassBroken
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem shortRun (s : Bounds a c k m) (f : Room a c (3*a) P)
    (ev : pop P (4*a+k+1) (5*a)%2=0)
    (miss : ¬P (3*a+(k+i))) (l : 1≤i) (u : i<m)
    (v : 1≤t) (w : t<m) (p : P (4*a+(k+t))) :
    (∀ z,m-2≤z → z≤m → P (3*a+z)) ∧ ¬P (4*a+(k+m)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have h (z) (a₁ : 4*a+k<z) (a₂ : z<5*a) (p : P z) : z<4*a+k+i := by
    exact Nat.lt_of_not_ge fun h=>miss (below s f p (by unfold D;omega) (by omega))
  obtain ⟨y,b,c₁,q,d⟩:=popOther (by omega : 4*a+k+1≤4*a+(k+t)) (by omega) p ev
  have :=h _ b c₁ q;have :=h _ (by omega) (by omega) p
  refine ⟨?_,fun e=>by have := h _ (by omega) (by omega) e;omega⟩
  intro z l u
  by_cases lt : 4*a+(k+t)≤4*a+k+z
  · exact below s f p (by unfold D;omega) (by omega)
  exact below s f q (by unfold D;omega) (by omega)

theorem dropEnd (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (mid : ∀ z,m<z → z≤k → P (3*a+z))
    (cap : ∀ x,P x → 4*a<x → 4*a+k<x ∧ x<5*a)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (ev : pop P (4*a+k+1) (5*a)%2=0)
    (same : P (4*a) ↔ P (3*a+(k+m)))
    (head : Head a j P) (early : j<m)
    (v : 1≤t) (w : t<m) (p : P (4*a+(k+t)))
    (miss : ¬P (3*a+(k+i))) (l : 1≤i) (u : i<m) :
    ¬goodAt a c off P (3*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  obtain ⟨run,last⟩:= shortRun s f ev miss l u v w p
  let R:=duo a c P (4*a-1) (4*a)
  have q (z) (u : z<k+m) : R (3*a+z) ↔ P (3*a+z) := by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  have e : pop (CrestPass.hole a R) 1 (a+1)%2=0 := by
    have l₁ : CrestPass.hole a R (k+m) := fun g=>g.1.2 (by unfold D;omega)
    have l₂ : CrestPass.hole a R a := fun g=>g.2 (by unfold D;omega)
    rw [countEnd s,bit1 l₁,bit1 l₂,
      popEq (P:=CrestPass.hole a R) (Q:=CrestPass.hole a P) (fun z _ d=>not_congr (q _ d))]
    have :=parity s h same;omega
  have a₃ : pop R (4*a+k+1) (5*a)%2=0 := by
    rw [popEq (P:=R) (Q:=P) (by
      intro z u v;unfold R;rw [duo_eq]
      refine and_iff_left_of_imp fun t=>?_
      have : z≠4*a+(k+m) := by rintro rfl;exact last t
      unfold Gone D;omega)]
    exact ev
  have b : Broken a c k m j R :=
    ⟨holdDuo s f (by omega) (by omega),⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩,
      fun z l u=>(q z (by omega)).mpr (mid z l u),
      fun z p w=>cap _ p.1.1 (by have :=p.2;unfold D at this;omega),
      e,a₃,fun g=>g.1.2 (by unfold D;omega),
      ⟨head.even,head.pos,(q _ (by omega)).mpr head.live,fun z b d p=>head.holes _ b d p.1.1⟩,
      early,fun z l u=>(q _ (by omega)).mpr (run z l u),i,l,u,fun g=>miss g.1.1⟩
  have d : cut a c R (3*a-1) = cut a c P (3*a-1) := by
    funext z;apply propext
    refine ⟨fun t=>⟨t.1.1.1,t.2⟩,fun t=>⟨⟨⟨t.1,?_⟩,?_⟩,t.2⟩⟩
    all_goals
      have c:=cap _ t.1;have d:=t.2;unfold D at d ⊢
      have : z≠4*a+(k+m) := by rintro rfl;exact last t.1
      omega
  rintro ⟨x,o⟩
  exact b.forbid s ⟨⟨⟨x,by unfold D;omega⟩,by unfold D;omega⟩,by rwa [d]⟩

#print axioms dropEnd

end
end Screen.DuoPass.FifthHigh.ZeroRead
