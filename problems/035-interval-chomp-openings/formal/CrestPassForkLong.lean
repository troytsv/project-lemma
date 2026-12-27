import CrestPassForkLoss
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
namespace Fork
open Dawn


theorem long (s : Bounds a c k m) (f : Room a c (3*a) P) (q0 : P (3*a))
    (q1 : P (3*a+1)) (q2 : P (3*a+2)) (mid : Mid a k m P)
    (hm : ¬P (3*a+(k+m))) (a0 : ¬P (4*a))
    (cap : ∀ y, P y → y≤4*a+k+1)
    (ev : xs a (k+2) P%2=0) (d : hs a P%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    have alt (j) (l : 2≤j) (u : j<k+m) (p : P (3*a+j)) :
        Answer a c P (3*a+j) (3*a+1) := by
      let R:=duo a c P (3*a+j) (3*a+1)
      have r : cut a c P (3*a+j) (3*a+1):=⟨q1,by unfold D;omega⟩
      refine ⟨p,r,Narrow.bare (P:=R) s (kept s.toSize f (by omega) (by omega))
        ⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_ ?_ ?_⟩
      · intro y p;have :=cap _ p.1.1;have :=p.2;unfold D at this;omega
      · exact .inr (iff_of_false (fun p=>a0 p.1.1)
          (fun p=>hm (by rw [←Nat.add_assoc];exact p.1.1)))
      · change hs a R%2=0
        unfold R duo;rw [dual s r (by omega) (by omega),dual s p (by omega) (by omega)];omega
      exact maxTwo (i:=j) (j:=j) (by
        intro y l u p;apply Classical.byContradiction;intro g
        exact p ⟨⟨mid _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases l : x≤3*a
    · exact allLow s f q0 q1 (mid _ (by omega) (by omega)) _ l ⟨p,z⟩
    by_cases b : 4*a<x
    · have :=cap _ p
      obtain ⟨y,l',u',p',j⟩:=popOther (by omega : 4*a+1≤x) (by omega : x<4*a+(k+2)) p ev
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      have kept (t) (l : t≤4*a) (p : P t) : duo a c P x y t:=
        ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
      refine (Interval.recursion.mp z).2 ⟨_,⟨p',by unfold D;omega⟩,ih _ (t ▸ dec)
        (CrestPass.kept s.toSize f (by omega) (by omega))
        (kept _ (by omega) q0) (kept _ (by omega) q1) (kept _ (by omega) q2)
        (fun j l u=>kept _ (by omega) (mid _ l u))
        (fun p=>hm p.1.1) (fun p=>a0 p.1.1)
        (fun x p=>cap x p.1.1) ?_ ?_ rfl⟩
      · have d:=dropTwo (a:=a) (c:=c) (l:=4*a+1) (b:=4*a+(k+2)) p p' j.symm
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        unfold xs at ev ⊢;unfold duo at d;omega
      rw [extra (by omega),extra (by omega)];exact d
    have w : x≠4*a:=by intro e;subst x;exact a0 p
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    have y : i≠k+m:=by intro e;subst i;exact hm p
    by_cases t : i=1
    · subst i;exact ((alt _ (by omega) (by omega) q2).flip (by unfold D;omega)).reject ⟨p,z⟩
    exact (alt _ (by omega) (by omega) p).reject ⟨p,z⟩

#print axioms long
end Fork

end
end Screen.DuoPass.FifthHigh
