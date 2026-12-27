import CrestPassDawnMid
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem aimAny (s : Bounds a c k m) (g : EvenY a c k m) (h : Rail a c k P)
    (d : hs a P%2=1) (mid : Mid a k m P) (q : ∃ j, 2≤j ∧ j≤m ∧ ¬P (3*a+j)) (l : 2≤i) (u : i<a)
    (v : P (3*a+i)) (r : ys a k (cut a c P (3*a+i))%2=0) :
    Answer a c P (3*a+i) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=cut a c P (3*a+i)
  let T:=cut a c R (4*a+1)
  have b : Rail a c k R:=h.trim s (by omega) (by omega) (.inl (by omega))
  have f : Room a c (3*a) T:=kept s.toSize h.f (by omega) (by omega)
  have a₀ : T (3*a) := ⟨b.q0,by unfold D;omega⟩
  have a₁ : T (3*a+1) := ⟨b.q1,by unfold D;omega⟩
  have cap (x) (p : T x) (l : 4*a<x) : 4*a+k<x ∧ x<5*a := by
    have := b.top _ p.1 (by omega);have z:=p.2;unfold D at z;omega
  have z : hs a T%2=0 := by
    unfold T R;rw [extra (by omega),h.holes s (by omega) u v];omega
  have m' : ∀ j, m<j → j≤k → j≠i → T (3*a+j) := by
    intro j a' b' e
    exact ⟨⟨mid _ a' b',by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨v,b.tip,?_⟩
  change Loss a c off T
  by_cases t : m<i ∧ i≤k
  · refine Narrow.bare s f a₀ ?_ (.inl a₁) z ?_
    · intro x q;apply Nat.le_of_not_gt;intro l
      have :=cap _ q l;exact q.1.2 (by unfold D;omega)
    rw [popSingle (x:=i) (by omega) (by omega) (fun p=>p.1.2 (.inl rfl))
      (by intro j d e p;exact Classical.byContradiction fun n=>p (m' _ (by omega) (by omega) n))]
    omega
  refine g _ f a₀ a₁ (fun j l r=>m' _ l r (by omega)) z cap ?_
    (by obtain ⟨j,l,u,p⟩:=q;exact ⟨j,l,u,fun r=>p r.1.1⟩)
  have eq : ys a k T=ys a k R := by
    apply popEq;intro j l r;exact and_iff_left (by unfold D;omega)
  rw [eq];exact r


theorem dive (s : Bounds a c k m) (g : EvenY a c k m)
    (t : Last a c k m) (h : Rail a c k P) (d : hs a P%2=1) (mid : Mid a k m P)
    (q : ¬P (3*a+2)) (l : 2≤i) (u : i<a) : ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l
  rintro ⟨p,z⟩
  by_cases y : ys a k (cut a c P (3*a+i))%2=0
  · exact (aimAny s g h d mid ⟨2,by omega,by omega,q⟩ l u p y).reject ⟨p,z⟩
  have rail:=h.trim s (by omega : 3*a+2≤3*a+i) (by omega) (.inl (by omega))
  have par : hs a (cut a c P (3*a+i))%2=0 := by rw [dual s p (by omega) u];omega
  obtain ⟨j,q,r⟩:=bounce s rail par (by omega) (fun r=>q r.1)
  refine (Interval.recursion.mp z).2 ⟨_,q,?_⟩
  rcases r with r|⟨r,z'|z'⟩
  · exact r
  · exact bright s g t r z'
  exact r.loss s g t z'

theorem stepOff (s : Bounds a c k m) (g : EvenY a c k m) (h : Rail a c k P)
    (d : hs a P%2=1) (mid : Mid a k m P) (q : ∃ j, 2≤j ∧ j≤m ∧ ¬P (3*a+j)) :
    ¬goodAt a c off P (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have j : ys a k (cut a c P (3*a+(m+1)))=0 := by
    apply pop0
    intro x l u p;exact p.2 (by unfold D;omega)
  have r:=aimAny s g h d mid q (by omega : 2≤m+1) (by omega)
    (mid _ (by omega) (by omega)) (by rw [j])
  exact (r.flip (by unfold D;omega)).reject

#print axioms dive
#print axioms stepOff
end Dawn

end
end Screen.DuoPass.FifthHigh
