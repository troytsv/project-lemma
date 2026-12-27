import GapPassComplete
import CoastPassBothEven
import ZeroPassLift
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

structure Sides (a c k n : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  same : P (4*a) ↔ ¬P (3*a+k+n)
  missing : ¬P (4*a+(k+n))
  cap : ∀ y, P y → segment a k n y
  e : pop P (4*a+2) (4*a+n+1)%2=0
  g : pop P (4*a+k+1) (5*a)%2=0
  d : pop (CrestPass.hole a P) 1 (a+1)%2=0
  v : ∀ i, n<i → i≤k → P (3*a+i)
  m : ∃ i, 2≤i ∧ i≤n ∧ ¬P (3*a+i)


theorem removePair (sz : Bounds a c k n) (h : Sides a c k n P) (p : P x) (q : P y)
    (d : x≠y) (atX : (4*a+2≤x ∧ x≤4*a+n ∧ 4*a+2≤y ∧ y≤4*a+n) ∨
      (4*a+k+1≤x ∧ x<5*a ∧ 4*a+k+1≤y ∧ y<5*a)) :
    Sides a c k n (duo a c P x y) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  obtain ⟨w,b,g⟩:=upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q d c
  refine ⟨CrestPass.kept sz.toSize h.f (by omega) (by omega),(w _ (by omega)).mpr h.q0,
    (w _ (by omega)).mpr h.q1,?_,fun g=>h.missing g.1.1,fun _ q=>h.cap _ q.1.1,?_,?_,?_,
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
    have :=g (4*a+k+1) (5*a) (by omega) (by omega) (by omega) (by omega) (by omega)
    have :=h.g;omega
  · rw [popEq (Q:=CrestPass.hole a P)]
    · exact h.d
    intro i l u;unfold CrestPass.hole;rw [w _ (by omega)]
  obtain ⟨i,l,u,r⟩:=h.m
  exact ⟨i,l,u,fun w=>r w.1.1⟩

theorem clip (sz : Bounds a c k n) (h : Sides a c k n P) (p : P x)
    (l : 3*a+2<x) (u : x≤4*a)
    (r : 4*a+2≤t) (w : t≤4*a+n) (q : P t) (b : D a c x t) :
    cut a c P x (3*a+2) ∧ Sides a c k n (duo a c P x (3*a+2)) := by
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
    ?_,fun g=>h.missing g.1.1,fun _ r=>h.cap _ r.1.1,?_,?_,Narrow.two (by omega) u (by omega) (by omega) p q2 (by omega) h.d c,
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


theorem Sides.first (sz:Bounds a c k n) (h:Sides a c k n P) :
    ¬goodAt a c off P (3*a+1) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  obtain ⟨y,p,l,r⟩: ∃ y,P y ∧ (y=4*a ∨ y=3*a+k+n) ∧
      (∀ z,P z → (z=4*a ∨ z=3*a+k+n) → z=y):=by
    by_cases m:P (4*a)
    · exact ⟨_,m,.inl rfl,fun z t w=>w.resolve_right (fun g=>h.same.mp m (g ▸ t))⟩
    exact ⟨3*a+k+n,Classical.byContradiction (mt h.same.mpr m),.inr rfl,fun z t w=>w.resolve_left (fun g=>m (g ▸ t))⟩
  let T:=duo a c P (3*a+1) y
  have eq (z) (l':4*a+k+1≤z) (r':z<5*a): T z ↔ P z:=by
    refine ⟨fun t=>t.1.1,fun t=>?_⟩
    obtain ⟨i,li,ui,gap⟩:=h.m
    have ln:4*a+k+1<z:=by
      apply Nat.lt_of_not_ge;intro e
      have g:=(Gap.physicalD sz.region).mp (show D a c (3*a+i) z by unfold D;omega)
      exact gap (h.f.ok.2 _ t _ (prepared sz _ (by omega)) g.1 g.2)
    have ne:z≠4*a+(k+n):=fun g=>h.missing (g ▸ t)
    exact ⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩
  refine Answer.reject (y:=y) ⟨h.q1,⟨p,by unfold D;omega⟩,
    paired sz (P:=T) (CrestPass.kept sz.toSize h.f (by omega) (by omega))
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩ (fun t=>t.1.2 (.inl rfl))
    (fun j l' u=>⟨⟨h.v _ l' u,by unfold D;omega⟩,by unfold D;omega⟩) ?_
    (Narrow.two (by omega) (by omega) (by omega) (by omega) h.q1 p (by omega) h.d c)
    (by rw [popEq eq];exact h.g) ?_ (fun g=>h.missing g.1.1)⟩
  · intro z p v
    have :=h.cap _ p.1.1;unfold segment at this;have g:=p.1.2;unfold D at g;omega
  rw [←Nat.add_assoc]
  exact iff_of_false (fun t=>t.2 (.inl (r _ t.1.1 (.inl rfl)).symm))
    (fun t=>t.2 (.inl (r _ t.1.1 (.inr rfl)).symm))

#print axioms clip
#print axioms Sides.first
end
end Screen.DuoPass.Film
