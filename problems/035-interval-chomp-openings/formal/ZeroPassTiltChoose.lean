import ZeroPassTiltSpare
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem FirstY.save (s : Bounds a c k m) (g : Shape a c k m P) (v : FirstY a k t P)
    (e : hs a P%2=1) (p : Head a j P) (u : j≤t)
    (high : ∃ i, t<i ∧ i≤m ∧ P (3*a+(k+i))) :
    ∃ y,P y ∧ Main a c k m (cut a c P y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=v.limit s g;have :=v.pos
  obtain ⟨i,l,r,b,d⟩ : ∃ i,t<i ∧ i≤m ∧ P (3*a+(k+i)) ∧ (i=t+1 ∨ ¬P (3*a+(k+(t+1)))) := by
    by_cases q : P (3*a+(k+(t+1)))
    · exact ⟨_,by omega,by omega,q,.inl rfl⟩
    obtain ⟨i,l,r,b⟩:=high;exact ⟨i,l,r,b,.inr q⟩
  have w := g.keep s (x:=3*a+(k+i)) (by omega) (by omega) (by omega)
  refine ⟨_,b,w,flipCount (by omega) (by omega) b e,?_,j,p.even,p.pos,
    ⟨p.live,by unfold D;omega⟩,fun _ l u t=>p.holes _ l u t.1⟩
  unfold ys
  rw [popSingle (x:=4*a+(k+t)) (by omega) (by omega) ⟨v.mem,by unfold D;omega⟩]
  intro x o z r
  have b:=v.lower x r.1 (by omega)
  apply Nat.le_antisymm _ b;apply Nat.le_of_not_gt;intro h
  rcases d with d|d
  · exact r.2 (by unfold D;omega)
  exact d (ZeroRead.below s g.f r.1 (by unfold D;omega) (by omega))

theorem FirstY.same (s : Bounds a c k m) (g : Shape a c k m P) (v : FirstY a k t P)
    (e : hs a P%2=1) (o : ys a k P%2=1) (p : Head a j P)
    (d : ∃ i, j<i ∧ i<t ∧ P (3*a+i)) :
    ∃ y,P y ∧ Main a c k m (cut a c P y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=v.limit s g;have :=p.pos
  obtain ⟨i,l,r,b⟩:=d
  have w := g.keep s (x:=3*a+i) (by omega) (by omega) (by omega)
  refine ⟨_,b,w,flipCount (by omega) (by omega) b e,?_,j,p.even,p.pos,
    ⟨p.live,by unfold D;omega⟩,fun _ l u t=>p.holes _ l u t.1⟩
  unfold ys
  rw [popEq (Q:=P)]
  · exact o
  intro z d h;unfold cut
  exact and_iff_left_of_imp fun q=>by have :=v.lower z q (by omega);unfold D;omega

theorem choose (s : Bounds a c k m) (g : Shape a c k m P)
    (e : hs a P%2=1) (o : ys a k P%2=1) :
    (∃ y,P y ∧ Loss a c off (cut a c P y)) ∨ ∃ y,P y ∧ Main a c k m (cut a c P y) := by
  obtain ⟨t,v⟩:=g.first s o
  obtain ⟨j,l,u,p,r⟩:=v.minQ s g
  by_cases odd : j%2=1
  · exact .inl (v.clearH s g e l u ⟨by omega,odd,p,r⟩)
  have head : Head a j P := ⟨by omega,l,p,r⟩
  by_cases high : ∃ i,t<i ∧ i≤m ∧ P (3*a+(k+i))
  · exact .inr (v.save s g e head u high)
  have d (i) (r : t<i) (b : i≤m) : ¬P (3*a+(k+i)):=fun x=>high ⟨i,r,b,x⟩
  by_cases w : j=t
  · subst j;exact .inl (v.clearQ s g e head (d _ (by omega) (by have :=v.limit s g;have :=s.l;omega)))
  exact .inr (v.same s g e o head (v.short s g e head (by omega) d))

#print axioms choose
end
end Screen.DuoPass.FifthHigh.Slant
