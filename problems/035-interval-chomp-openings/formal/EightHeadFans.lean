import EightHeadCoreTower

namespace EightHeadCore
open Interval
open Rim hiding ground
open MiddlePass
noncomputable section
variable {a c x y i j b v r t z : Nat} {P : Board}
set_option maxHeartbeats 1000000

-- MiddlePassFans with the lower offset bound relaxed to eight.
theorem splitLow (s : Range a c) (f : TwoFans a c i P) (p : P x) (l : a≤x) (j : x<a+i) :
    U a (cut a c P x) i+1=U a P i ∧ H a c (cut a c P x) i=H a c P i := by
  have := f.lt; have := s.width; have := s.offset
  exact ⟨dPop (by omega) l j p,cPop (by omega) (by unfold k;omega)⟩

theorem splitFar (s : Range a c) (_f : TwoFans a c i P) (p : P x) (l : a+k a c+i≤x) (j : x<2*a) :
    U a (cut a c P x) i=U a P i ∧ H a c (cut a c P x) i+1=H a c P i := by
  have := s.width;have := s.offset
  unfold k at l
  exact ⟨cPop (by omega) (by omega),dPop (by omega) l j p⟩

theorem eitherSide (s : Range a c) (f : TwoFans a c i P) (u : x<a) :
    U a (cut a c P x) i=U a P i ∨ H a c (cut a c P x) i=H a c P i := by
  have := f.lt;have := s.width;have := s.offset
  by_cases j : x<i
  · right; apply popEq;intro z l r;unfold k at l
    exact and_iff_left (by unfold D;omega)
  exact .inl (cPop (by omega) (by omega))

theorem noStep (s : Range a c) (f : TwoFans a c i P) (p : P x)
    (w : test a c i P) : ¬test a c i (cut a c P x) := by
  intro t
  have := f.lt;have := s.width;have := s.offset
  by_cases e : x<a
  · have := ground_one e p c
    have := eitherSide s f e
    rcases w with r | ⟨l,j,b,bu,u,d⟩ <;> rcases t with q | ⟨m,n,v,vu,h,k⟩ <;> try omega
    have l₀ := u.le h.1.1
    have l₁ : v≤b := h.le ⟨u.1,by have := h.1.2;unfold D at *;omega⟩
    omega
  have g : (U a (cut a c P x) i+1=U a P i ∧ H a c (cut a c P x) i=H a c P i) ∨
      (U a (cut a c P x) i=U a P i ∧ H a c (cut a c P x) i+1=H a c P i) :=
    (f.span _ p).elim (fun j=>.inl (splitLow s f p (by omega) j))
      (fun j=>.inr (splitFar s f p j.1 j.2))
  rcases w with w|⟨_,_,_⟩ <;> rcases t with t|⟨_,_,_⟩ <;> omega

theorem oddSide (s : Range a c) (f : TwoFans a c i P)
    (u : U a P i%2=0 ∨ H a c P i%2=0)
    (n : ¬(ground a P%2=0 ∧ U a P i%2=0 ∧ H a c P i%2=0)) :
    reply a c i P := by
  have := f.lt;have := s.width;have := s.offset
  by_cases e : ground a P%2=0
  · rcases u with l|l
    · have v : H a c P i %2=1 := by omega
      obtain ⟨x,j,t,p⟩ := popPoint (show H a c P i≠0 by omega)
      obtain ⟨m,h⟩ := splitFar s f p j t
      exact ⟨_,p,.inl ⟨by rw [ground_zero (by omega)];exact e,by omega,by omega⟩⟩
    obtain ⟨x,j,t,p⟩ := popPoint (show U a P i≠0 by omega)
    obtain ⟨m,h⟩ := splitLow s f p j t
    exact ⟨_,p,.inl ⟨by rw [ground_zero j];exact e,by omega,by omega⟩⟩
  by_cases k : U a P i=0
  · by_cases z : H a c P i=0
    · obtain ⟨x,_,l,p⟩ := popPoint (show ground a P≠0 by omega)
      refine ⟨_,p,.inl ⟨by have := ground_one l p c;omega,?_,?_⟩⟩
      · unfold U;rw [pop0 (fun j d r t=>by
          have := monoPop (l:=a) P (show j+1≤a+i by omega)
          unfold U at k;rw [pop,ite_eq_left d,bit1 t.1] at this;omega)]
      unfold H;rw [pop0 (fun j d r t=>by
        have := monoPop (l:=a+MiddlePass.k a c+i) P (show j+1≤2*a by omega)
        unfold H at z;rw [pop,ite_eq_left d,bit1 t.1] at this;omega)]
    obtain ⟨x,l,r,p⟩ := popPoint z
    unfold MiddlePass.k at l
    have q := f.field.2.2 x p (c-1) (.inl (by omega)) (by unfold D;omega)
    have w : U a (cut a c P (c-1)) i=U a P i := cPop (by omega) (by omega)
    refine ⟨_,q,.inl ⟨by have := ground_one (show c-1<a by omega) q c;omega,by omega,?_⟩⟩
    unfold H MiddlePass.k;rw [pop0 (by intro j i r t;apply t.2;unfold D;omega)]
  by_cases v : H a c P i%2=0
  · obtain ⟨x,l,r,p⟩ := popPoint k
    have q := f.field.2.2 x p 0 (.inl (by omega)) (by unfold D;omega)
    have w : H a c (cut a c P 0) i=H a c P i := by
      apply popEq;intro z l j;unfold MiddlePass.k at l
      exact and_iff_left (by unfold D;omega)
    refine ⟨_,q,.inl ⟨by have := ground_one (by omega : 0<a) q c;omega,?_,by omega⟩⟩
    unfold U;rw [pop0 (by intro j i r t;apply t.2;unfold D;omega)]
  obtain ⟨x,l,r,p⟩ := popPoint (show H a c P i≠0 by omega)
  unfold MiddlePass.k at l
  have q := f.field.2.2 x p (c-1) (.inl (by omega)) (by unfold D;omega)
  have w : U a (cut a c P (c-1)) i=U a P i := cPop (by omega) (by omega)
  refine ⟨_,q,.inl ⟨by have := ground_one (show c-1<a by omega) q c;omega,by omega,?_⟩⟩
  unfold H MiddlePass.k;rw [pop0 (by intro j i r t;apply t.2;unfold D;omega)]


-- MiddlePassParity with the lower offset bound relaxed to eight.
theorem sparePair (s : Range a c) (f : TwoFans a c i P) (e : b<i) (w : MinB a P b)
    (j : i≤v) (l : v<c-1) (p : P (a+k a c+v)) (n : ground a P%2≠b%2) :
    pop P (b+1) (v+1)≠0 ∨ pop P (k a c+v+1) a≠0 := by
  have := s.width;have := s.odd;have := s.offset
  unfold k at *
  have m : pop P 0 (b+1)=b+1 := by
    rw [popfull (fun z d u=>f.field.2.2 _ w.1 z (.inl (by omega)) (by unfold D;omega))]
    omega
  have r : pop P (v+1) (a+2-2*c) = a+2-2*c-(v+1) :=
    popfull (fun z d u=>f.field.2.2 _ p z (.inl u) (by unfold D;omega))
  have y : pop P (a+2-2*c) (a+1-c) = 0 := pop0 (by
    intro z d u t
    have := f.field.1 _ t;unfold first hole at this;omega)
  have z : pop P (a+1-c) (a+1-c+v+1)=a+1-c+v+1-(a+1-c) :=
    popfull (fun z d u=>f.field.2.2 _ p z (.inr d) (by unfold D;omega))
  unfold ground at n
  rw [Gap.add _ (j:=b+1) (by omega) (by omega),
      Gap.add _ (l:=b+1) (j:=v+1) (by omega) (by omega),
      Gap.add _ (l:=v+1) (j:=a+2-2*c) (by omega) (by omega),
      Gap.add _ (l:=a+2-2*c) (j:=a+1-c) (by omega) (by omega),
      Gap.add _ (l:=a+1-c) (j:=a+1-c+v+1) (by omega) (by omega)] at n
  omega

theorem minKeep (s : Range a c) (w : MinB a P b)
    (l : b<x) (u : x<a) : MinB a (cut a c P x) b := by
  have := s.width;have := s.offset
  exact ⟨survives w.1 (by omega) (by omega),fun j e t=>w.2 _ e t.1⟩

theorem cutLeft (s : Range a c) (f : TwoFans a c i P) (e : b<i) (w : MinB a P b)
    (j : i≤v) (l : v<c-1) (first : ∀ z, a+k a c+i≤z → z<a+k a c+v → ¬P z)
    (x₀ : pop P (b+1) (v+1)≠0)
    (n : ground a P%2≠b%2) (t : H a c P i%2=1) :
    reply a c i P := by
  have := s.width;have := s.offset
  obtain ⟨x,r,h,p,none⟩ := popMin x₀
  have m := minKeep s w (by omega : b<x) (by omega)
  have k' : U a (cut a c P x) i=1 := by
    apply popSingle (by omega) (by omega) m.1
    intro z d u k
    have a₁ : b≤z-a := w.le (by rw [Nat.add_sub_of_le d]; exact k.1)
    have := k.2;unfold D at this
    by_cases t : z=a+b
    · exact t
    exact False.elim (none (z-a) (by omega) (by omega)
      (f.field.2.2 _ k.1 _ (.inl (by omega)) (by unfold D;omega)))
  have q : H a c (cut a c P x) i=H a c P i := by
    apply popEq
    intro z d u
    refine ⟨fun v=>v.1,fun y=>⟨y,?_⟩⟩
    by_cases w : a+k a c+v ≤ z
    · unfold k at w; unfold D;omega
    exact False.elim (first _ d (by omega) y)
  exact ⟨_,p,.inr ⟨by rw [k'],by rw [q,t],b,e,m,by have := ground_one (by omega : x<a) p c;omega⟩⟩

theorem cutRight (s : Range a c) (f : TwoFans a c i P) (e : b<i) (w : MinB a P b)
    (j : i≤v) (_l : v<c-1) (p : P (a+k a c+v))
    (first : ∀ z, a+k a c+i≤z → z<a+k a c+v → ¬P z)
    (x₀ : pop P (k a c+v+1) a≠0)
    (n : ground a P%2≠b%2) (t : U a P i%2=1) : reply a c i P := by
  have := s.width;have := s.offset
  unfold k at *
  obtain ⟨x,r,h,y,none⟩ := popMin x₀
  have m := minKeep s w (by omega : b<x) h
  have q : U a (cut a c P x) i=U a P i := cPop (by omega) (by omega)
  have k' : H a c (cut a c P x) i=1 := by
    unfold H k
    apply popSingle (by omega) (by omega) (survives (x:=x) (c:=c) p (by omega) (by omega))
    intro z d u k
    have a₁ : a+(a+1-c)+v≤z := Nat.le_of_not_lt (fun e=>first z d e k.1)
    have := k.2;unfold D at this
    by_cases t : z=a+(a+1-c)+v
    · exact t
    exact False.elim (none (z-a) (by omega) (by omega)
      (f.field.2.2 _ k.1 _ (.inr (by omega)) (by unfold D;omega)))
  exact ⟨_,y,.inr ⟨by rw [q,t],by rw [k'],b,e,m,by have := ground_one h y c;omega⟩⟩

theorem reach (s : Range a c) (f : TwoFans a c i P) (w : ¬test a c i P) : reply a c i P := by
  by_cases e : U a P i%2=0 ∨ H a c P i%2=0
  · exact oddSide s f e (fun t=>w (.inl t))
  have := s.width;have := s.offset
  obtain ⟨b,t,m⟩ := lowMin (show U a P i≠0 by omega)
  have n : ground a P%2≠b%2 := fun n=>w (.inr ⟨by omega,by omega,b,t,m,n⟩)
  obtain ⟨x,l,u,p,j⟩ := popMin (show H a c P i≠0 by omega)
  let v := x-(a+k a c)
  have eq : a+k a c+v=x := by unfold v;omega
  have q : v<c-1 := by unfold k at eq;omega
  have d : i≤v := by omega
  have y : P (a+k a c+v) := eq.symm ▸ p
  have g : ∀ z, a+k a c+i≤z → z<a+k a c+v → ¬P z := by rw [eq];exact j
  rcases sparePair s f t m d q y n with r|r
  · exact cutLeft s f t m d q g r n (by omega)
  exact cutRight s f t m d q y g r n (by omega)

theorem fanRule (s : Range a c) : FanLaw a c := by
  intro i P f
  have := s.width;have := s.offset
  change Loss a c off P ↔ test a c i P
  induction z : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (x) (p : P x) : Loss a c off (cut a c P x) ↔ test a c i (cut a c P x) :=
      ih _ (z ▸ dropSize a c p _ (by have := f.lt;have := f.span _ p;omega)) _ (f.next x) rfl
    rw [recursion]
    constructor
    · rintro ⟨_,t⟩
      apply Classical.byContradiction
      intro no
      obtain ⟨x,p,g⟩ := reach s f no
      exact t ⟨_,p,(step _ p).mpr g⟩
    intro k
    exact ⟨fun t=>t,fun ⟨x,p,t⟩=>noStep s f p k ((step _ p).mp t)⟩

end
end EightHeadCore
