import CrestPassDawnFall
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


theorem dive3 (s : Bounds a c k m) (g : EvenY a c k m)
    (t : Last a c k m) (u : Last3 a c k m) (h : Rail a c k P)
    (d : hs a P%2=1) (mid : Mid a k m P)
    (q : ¬P (3*a+3)) (two : P (3*a+2)) (even : ys a k P%2=0) (l : 2≤i) (b : i<a) : ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rintro ⟨p,z⟩
  by_cases y : ys a k (cut a c P (3*a+i))%2=0
  · exact (aimAny s g h d mid ⟨3,by omega,by omega,q⟩ l b p y).reject ⟨p,z⟩
  let R:=cut a c P (3*a+i)
  have rail:=h.trim s (by omega : 3*a+2≤3*a+i) (by omega) (.inl (by omega))
  have par : hs a R%2=0 := by unfold R;rw [dual s p (by omega) b];omega
  have vy : ys a k R%2=1 := by unfold R;omega
  have e : R (3*a+2) := by
    by_cases d' : i=2
    · subst i
      have eq : ys a k (cut a c P (3*a+2))=ys a k P := by
        apply popEq;intro x l u;apply and_iff_left_of_imp;intro v
        apply Classical.byContradiction;intro d
        exact q (h.link s v (by omega) u (by omega) (by omega) (by omega) (by unfold D at d;omega))
      exact False.elim (y (eq.symm ▸ even))
    exact ⟨two,by unfold D;omega⟩
  by_cases n : R (4*a+k+m)
  · have full : Full a k m R := fun j l u=>rail.link s n (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨j,x,h⟩:=branch s rail par full (i:=2) ⟨by omega,by omega,e,by intros;omega⟩
      rfl (by intro x v l;apply Nat.le_of_not_gt;intro d
              exact q (rail.link s v l (by omega) (by omega) (by omega) (by omega) (by omega)).1) vy
    exact (Interval.recursion.mp z).2 ⟨_,x,h⟩
  by_cases w : R (3*a+(k+m))
  · have eq : ys a k (cut a c R (3*a+(k+m)))=ys a k R := by
      apply popEq;intro x t u;apply and_iff_left_of_imp;intro q
      have g : x≠4*a+k+m:=by intro z;subst x;exact n q
      unfold D;omega
    exact (Interval.recursion.mp z).2 ⟨_,w,fall s g t u (rail.trim s (by omega) (by omega)
      (.inl (by omega))) (by rw [dual s w (by omega) (by omega)];omega) (by rwa [eq])
      (fun p=>q p.1.1) (fun p=>p.2 (.inl rfl))⟩
  have eq : ys a k (cut a c R (3*a+2))=ys a k R := by
    apply popEq;intro x l u;apply and_iff_left_of_imp;intro v
    apply Classical.byContradiction;intro d
    exact q (rail.link s v (by omega) u (by omega) (by omega) (by omega) (by unfold D at d;omega)).1
  exact (Interval.recursion.mp z).2 ⟨_,e,Odd.loss s g t
    ⟨rail.trim s (by omega) (by omega) (.inl (by omega)),fun p=>p.2 (.inl rfl),
      by rw [dual s e (by omega) (by omega)];omega,by rwa [eq]⟩ (fun p=>w p.1)⟩

theorem rise3 {I : Board → Prop} (s : Bounds a c k m) (g : EvenY a c k m)
    (t : Last a c k m) (u : Last3 a c k m)
    (h : Rail a c k P) (d : hs a P%2=1) (mid : Mid a k m P)
    (q : ¬P (3*a+3)) (e : ys a k P%2=0) (r : I P)
    (sub : ∀ P Q, I P → (∀ x, Q x → P x) → (∀ x, x<4*a → P x → Q x) → I Q)
    (q1 : ∀ P, Rail a c k P → I P → ys a k P%2=0 → ¬goodAt a c off P (3*a+1))
    (q2 : ∀ P, I P → P (3*a+2)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,b⟩
    by_cases l : x≤3*a
    · exact Narrow.allLow s h.f h.q0 h.q1 (mid _ (by omega) (by omega)) _ l ⟨p,b⟩
    by_cases w : 4*a≤x
    · rcases h.top _ p w with rfl|⟨a',u⟩
      · exact stepOff s g h d mid ⟨3,by omega,by omega,q⟩ ⟨p,b⟩
      obtain ⟨y,l',u',p',j⟩:=popOther (by omega : 4*a+k+1≤x) u p e
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) u
      have rail:=(h.trim s (x:=x) (by omega) u (.inr a')).trim s (x:=y) (by omega) u' (.inr (by omega))
      have kept (i) (l : i<a) (d : P (3*a+i)) : duo a c P x y (3*a+i) :=
        ⟨⟨d,by unfold D;omega⟩,by unfold D;omega⟩
      refine (Interval.recursion.mp b).2 ⟨_,⟨p',by unfold D;omega⟩,ih _ (n ▸ dec)
        rail (by rw [extra (by omega),extra (by omega)];exact d)
        (fun j l u=>kept _ (by omega) (mid _ l u))
        (fun p=>q p.1.1) ?_ (sub _ _ r (fun _ p=>p.1.1)
          (fun j l q=>⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩)) rfl⟩
      have t':=dropTwo (a:=a) (c:=c) (l:=4*a+k+1) (b:=5*a) p p' j.symm
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold ys at e ⊢;unfold duo at t';omega
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases a' : i=1
    · subst i
      exact q1 _ h r e ⟨p,b⟩
    exact dive3 s g t u h d mid q (q2 _ r) e (by omega) (by omega) ⟨p,b⟩

#print axioms rise3
end Dawn

end
end Screen.DuoPass.FifthHigh
