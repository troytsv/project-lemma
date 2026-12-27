import MiddleFringeBackPier

namespace Screen.Coast.Back
open Interval Current.Wide.Arch Screen.DuoPass Screen.DuoPass.FanFifth
noncomputable section
variable {a c k m x y z i j t v : Nat} {P Q : Board}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.DuoPass.EdgeFifth.Solo


open FifthHigh
theorem Pier.north (s : Bounds a c k m) (g : Pier a c k m i j P)
    (_p : P x) (b : x<3*a) (q : cut a c P x y) (d : 4*a<y) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have par:=g.par
  obtain ⟨l,u⟩:=g.cap _ q.1 d
  have h:=q.2;unfold D at h
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:2*a≤x)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤z)
  by_cases e:t=m
  · subst t
    obtain ⟨rfl,rfl⟩:=par
    exact (Back.north s g.f g.q).reject
  have q0 : P (3*a) := (g.q 0 (by omega)).mpr (by omega)
  have q1 : ¬P (3*a+1) := by rw [g.q _ (by omega)];omega
  let a' := pop P (3*a+2) (3*a+(m-3)+1)
  refine (northN s g.f q0 q1 (by omega : 4≤t) (by omega) ((g.q _ (by omega)).mpr (by omega))
    (fun z l h=>(g.q _ (by omega)).mpr (by omega)) (decide (a'%2=1)) ?_).reject
  change a'%2=_
  by_cases t:a'%2=1 <;> simp [t] <;> omega

theorem Pier.loss (s : Bounds a c k m) (g : Pier a c k m i j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases b : 4*a<x
    · obtain ⟨l,u⟩:=g.cap x p b
      obtain ⟨y,j',z,q,d⟩:=popOther (by omega : 4*a+k+1≤x) (by omega) p g.ev
      obtain ⟨e,_,w⟩:=Narrow.upperPair b (by omega) (by omega) z p q d.symm c
      let R:=Interval.duo a c P x y
      have dec := size_down (Q:=R) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine (recursion.mp r).2 ⟨y,⟨q,by unfold D;omega⟩,ih _ (n ▸ dec) ?_ rfl⟩
      refine ⟨CrestPass.kept s.toSize g.f (by omega) (by omega),g.par,
        fun z l=>(e _ (by omega)).trans (g.q _ l),fun z p h=>g.cap _ p.1.1 h,?_⟩
      have w₀:=w (4*a+k+1) (5*a) (by omega) (by omega) j' z (by omega)
      have e:=g.ev;unfold ys at e ⊢;unfold Interval.duo at w₀;omega
    by_cases surv : ∃ z,4*a<z ∧ cut a c P x z
    case neg =>
      have t : Plain a c k m 0 i j (GapPass.short a P) := by
        refine ⟨GapPass.shorten g.f,fun z h=>h.2,g.par, .inl rfl,?_⟩
        intro z u;unfold GapPass.short;rw [g.q _ u];omega
      have e : cut a c (GapPass.short a P) x=cut a c P x := by
        funext z;apply propext
        exact ⟨fun p=>⟨p.1.1,p.2⟩,fun q=>⟨⟨q.1,Nat.le_of_not_gt fun h=>surv ⟨z,h,q⟩⟩,q.2⟩⟩
      exact (recursion.mp (t.loss s)).2 ⟨x,⟨p,by omega⟩,by rwa [e]⟩
    obtain ⟨z,w,q⟩:=surv
    by_cases u:x<3*a
    · exact g.north s p u q w ⟨p,r⟩
    by_cases e:x=3*a
    · subst x
      have f : Room a c (3*a+1) P := by
        refine ⟨g.f.toReady,?_⟩
        intro y l u;by_cases v:y<3*a
        · exact g.f.haveAt _ l v
        rw [show y=3*a by omega];exact p
      exact (CoastPass.zero s.toSize s.e f (by omega)).reject ⟨p,r⟩
    by_cases a:x=4*a
    · subst x;exact (g.top s).reject ⟨p,r⟩
    exact g.high s p (by omega) (by omega) q w ⟨p,r⟩
#print axioms Pier.loss


open FifthHigh
structure Bay (a c k m i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  par : i=2 ∧ j=k+(m-1)
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ z≠k+m)
  tip : P (4*a+1)
  cap : ∀ z,P z → 4*a+1<z → 4*a+k+4≤z ∧ z<4*a+k+(m-1)
  ev : ys a k P%2=1

theorem Bay.one (s : Bounds a c k m) (g : Bay a c k m i j P)
    (u : 4*a+1<y) (p : P y) : Answer a c P (3*a+1) y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b:=g.par
  obtain ⟨l,w⟩:=g.cap _ p u
  let R:=Interval.duo a c P (3*a+1) y
  refine ⟨(g.q 1 (by omega)).mpr (by omega),⟨p,by unfold D;omega⟩,Pier.loss s (P:=R) (i:=i) (j:=j) ?_⟩
  refine ⟨CrestPass.kept s.toSize g.f (by omega) (by omega),b,?_,?_,?_⟩
  · intro z v;unfold R Interval.duo cut;rw [g.q _ v]
    have w₁ : ¬D a c (3*a+1) (3*a+z) ↔ z≠1 := by unfold D;omega
    rw [w₁,and_iff_left (by unfold D;omega : ¬D a c y (3*a+z))]
    exact ⟨fun h=>⟨h.2,h.1⟩,fun h=>⟨h.2,h.1⟩⟩
  · intro z q h;exact g.cap _ q.1.1 (by have :=q.1.2;unfold D at this;omega)
  have d:=popDrop (P:=P) (Q:=R) (by omega : 4*a+k+1≤y) (by omega : y<5*a) p (by
    intro z h e
    unfold R Interval.duo cut
    rw [and_iff_left_of_imp (show P z → ¬D a c (3*a+1) z from fun v=>by have :=g.cap _ v (by omega);unfold D;omega),
      show ¬D a c y z ↔ z≠y by unfold D;omega])
  have :=g.ev;unfold ys at this ⊢;omega

theorem Bay.holes (s : Bounds a c k m) (g : Bay a c k m i j P)
    (l : 2≤x) (u : x<a) (p : P (3*a+x)) :
    hs a (cut a c P (3*a+x))=4 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have par:=g.par
  have r : hs a P=3 := threePop (by omega : 1≤i) (by omega) (by omega : 1≤j) (by omega)
    (by omega) (by omega : 1≤k+m) (by omega) (by omega) (by omega)
    (by intro z l u;unfold CrestPass.hole;rw [g.q _ (by omega)];omega)
  have d:=popDrop (P:=CrestPass.hole a (cut a c P (3*a+x))) (Q:=CrestPass.hole a P)
    (by omega : 1≤x) (by omega : x<a+1) (fun t=>t.2 (.inl rfl)) (by
      intro z h e;unfold CrestPass.hole cut
      rw [show ¬D a c (3*a+x) (3*a+z) ↔ z≠x by unfold D;omega]
      by_cases t:z=x
      · subst z;simp [p]
      simp [t])
  unfold hs at r ⊢;omega

theorem Bay.odd (s : Bounds a c k m) (g : Bay a c k m i j P)
    (l : 2≤x) (u : x<a) (p : P (3*a+x)) (h : ys a k (cut a c P (3*a+x))%2=1) :
    Answer a c P (3*a+x) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have par:=g.par
  let T:=cut a c P (3*a+x)
  let R:=cut a c T (4*a)
  have top : T (4*a):=⟨by rw [show 4*a=3*a+a by omega,g.q _ (by omega)];omega,by unfold D;omega⟩
  have rail : Rail a c k R := by
    refine ⟨CrestPass.kept s.toSize g.f (by omega) (by omega),
      ⟨⟨(g.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨(g.q 1 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨g.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro z q v;by_cases b:z=4*a+1
    · exact .inl b
    have :=g.cap _ q.1.1 (by have :=q.2;unfold D at this;omega)
    right;omega
  have d : hs a R%2=1 := by
    have e:=popDrop (P:=CrestPass.hole a R) (Q:=CrestPass.hole a T) (by omega : 1≤a)
      (by omega : a<a+1) (fun q=>q.2 (by unfold D;omega)) (by
        intro z h u;unfold CrestPass.hole R cut
        by_cases d:z=a
        · subst z;rw [show 3*a+a=4*a by omega];simp [top,D]
        rw [and_iff_left (by unfold D;omega : ¬D a c (4*a) (3*a+z)),and_iff_left d])
    have h : hs a T=4:=g.holes s l u p
    unfold hs at h ⊢;omega
  have w : ys a k R%2=1 := by
    unfold ys;rw [popEq (Q:=T) (by intro z l b;unfold R cut;rw [and_iff_left (by unfold D;omega : ¬D a c (4*a) z)])]
    exact h
  have night : Night a k m R := fun z=>by have :=(g.q _ (by omega)).mp z.1.1;omega
  have hole : ¬R (3*a+i) := fun z=>by have :=(g.q _ (by omega)).mp z.1.1;omega
  refine ⟨p,top,?_⟩
  obtain ⟨rfl,_⟩:=par
  exact FifthHigh.Odd.loss s (evenTop s) (closeBoth s).1 ⟨rail,hole,d,w⟩ night

theorem Bay.even (s : Bounds a c k m) (g : Bay a c k m i j P)
    (l : 2≤x) (u : x<a) (p : P (3*a+x)) (h : ys a k (cut a c P (3*a+x))%2=0) :
    Answer a c P (3*a+x) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have par:=g.par
  let T:=cut a c P (3*a+x)
  let R:=cut a c T (4*a+1)
  have f : Room a c (3*a) R:=CrestPass.kept s.toSize g.f (by omega) (by omega)
  have cap (z) (q:R z) (v:4*a<z) : 4*a+k<z ∧ z<5*a := by
    have :=g.cap _ q.1.1 (by have :=q.2;unfold D at this;omega)
    omega
  have t (z) (l:z<a) (w:z≠x) (e:z≠i) (d:z≠j) (k₁:z≠k+m) : R (3*a+z) :=
    ⟨⟨(g.q _ (by omega)).mpr ⟨e,d,k₁⟩,by unfold D;omega⟩,by unfold D;omega⟩
  have q0 : R (3*a):=t 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have q1:=t 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have ev : hs a R%2=0 := by
    unfold hs;rw [popEq (Q:=CrestPass.hole a T) (by
      intro z b d;unfold CrestPass.hole R cut
      rw [and_iff_left (by unfold D;omega : ¬D a c (4*a+1) (3*a+z))])]
    exact congrArg (fun n=>n%2) (g.holes s l u p)
  have ys' : ys a k R%2=0 := by
    unfold ys;rw [popEq (Q:=T) (by intro z l b;unfold R cut;rw [and_iff_left (by unfold D;omega : ¬D a c (4*a+1) z)])]
    exact h
  refine ⟨p,⟨g.tip,by unfold D;omega⟩,?_⟩
  by_cases d:m<x ∧ x≤k
  · have v : ∃ z,m<z ∧ z≤k ∧ R (3*a+z) := by
      by_cases e:x=k
      · exact ⟨k-1,by omega,by omega,t _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      exact ⟨k,by omega,by omega,t _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    refine Narrow.bareAny s f q0 ?_ (.inl q1) ev v
    intro z q;apply Nat.le_of_not_gt;intro h
    have :=cap _ q h
    exact q.1.2 (by unfold D;omega)
  exact liftCore s ⟨f,q0,(fun z b u=>t _ (by omega) (by omega) (by omega) (by omega) (by omega)),
    cap,ev,ys'⟩ q1 ⟨i,by omega,by omega,fun q=>((g.q _ (by omega)).mp q.1.1).1 rfl⟩

theorem Bay.loss (s : Bounds a c k m) (g : Bay a c k m i j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have par:=g.par
  have q0 : P (3*a):=(g.q 0 (by omega)).mpr (by omega)
  have q1:=(g.q 1 (by omega)).mpr (by omega)
  have mid:=(g.q (k-1) (by omega)).mpr (by omega)
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  by_cases l:x≤3*a
  · exact Narrow.allLow s g.f q0 q1 mid x l ⟨p,r⟩
  by_cases high:4*a+1<x
  · exact ((g.one s high p).flip (by unfold D;omega)).reject ⟨p,r⟩
  by_cases one:x=3*a+1
  · subst x
    have w:=g.ev;unfold ys at w
    obtain ⟨y,b,u,q,_⟩:=popMin (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
    exact (g.one s (by omega) q).reject ⟨p,r⟩
  by_cases top:x=4*a+1
  · subst x
    have e : ys a k (cut a c P (3*a+m))=0 := by
      apply pop0;intro z l u q
      exact q.2 (by unfold D;omega)
    exact ((g.even s (by omega : 2≤m) (by omega) ((g.q _ (by omega)).mpr (by omega))
      (by rw [e])).flip (by unfold D;omega)).reject ⟨p,r⟩
  by_cases base:x=4*a
  · subst x
    let z:=3
    have r' : 2≤z ∧ z<a ∧ z≠i ∧ z≠j ∧ z≠k+m := by unfold z;omega
    have w : ys a k (cut a c P (3*a+z))=ys a k P := by
      apply popEq
      intro t l u;unfold cut
      apply and_iff_left_of_imp
      intro t';have :=g.cap _ t' (by omega);unfold D z;omega
    exact ((g.odd s r'.1 (by omega) ((g.q _ (by omega)).mpr (by omega))
      (by rw [w];exact g.ev)).flip (by unfold D;omega)).reject ⟨p,r⟩
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  by_cases h:ys a k (cut a c P (3*a+z))%2=0
  · exact (g.even s (by omega) (by omega) p h).reject ⟨p,r⟩
  exact (g.odd s (by omega) (by omega) p (by omega)).reject ⟨p,r⟩
#print axioms Bay.loss

end
end Screen.Coast.Back
