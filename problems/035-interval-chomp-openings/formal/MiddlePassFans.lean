import MiddlePassSpec
namespace MiddlePass
open Interval Rim
noncomputable section
variable {a c x i b v : Nat} {P : Board}

def test (a c i : Nat) (P : Board) :=
  (ground a P%2=0 ∧ U a P i%2=0 ∧ H a c P i%2=0) ∨
  (U a P i%2=1 ∧ H a c P i%2=1 ∧ ∃ b, b<i ∧ MinB a P b ∧ ground a P%2=b%2)

def reply (a c i : Nat) (P : Board) := ∃ x, P x ∧ test a c i (cut a c P x)

theorem MinB.le (u : MinB a P b) (q : P (a+v)) : b≤v :=
  Nat.le_of_not_lt (fun j=>u.2 v j q)

theorem TwoFans.next (f : TwoFans a c i P) (x : Nat) : TwoFans a c i (cut a c P x) :=
  ⟨f.field.cutAt (Nat.zero_le _),f.lt,fun z u=>f.span z u.1⟩

theorem splitLow (s : Size a c) (f : TwoFans a c i P) (p : P x) (l : a≤x) (j : x<a+i) :
    U a (cut a c P x) i+1=U a P i ∧ H a c (cut a c P x) i=H a c P i := by
  have := f.lt; have := s.width; have := s.offset
  exact ⟨dPop (by omega) l j p,cPop (by omega) (by unfold k;omega)⟩

theorem splitFar (s : Size a c) (_f : TwoFans a c i P) (p : P x) (l : a+k a c+i≤x) (j : x<2*a) :
    U a (cut a c P x) i=U a P i ∧ H a c (cut a c P x) i+1=H a c P i := by
  have := s.width;have := s.offset
  unfold k at l
  exact ⟨cPop (by omega) (by omega),dPop (by omega) l j p⟩

theorem eitherSide (s : Size a c) (f : TwoFans a c i P) (u : x<a) :
    U a (cut a c P x) i=U a P i ∨ H a c (cut a c P x) i=H a c P i := by
  have := f.lt;have := s.width;have := s.offset
  by_cases j : x<i
  · right; apply popEq;intro z l r;unfold k at l
    exact and_iff_left (by unfold D;omega)
  exact .inl (cPop (by omega) (by omega))

theorem noStep (s : Size a c) (f : TwoFans a c i P) (p : P x)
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

theorem lowMin (u : U a P i≠0) : ∃ b, b<i ∧ MinB a P b := by
  obtain ⟨x,l,r,p,g⟩ := popMin u
  exact ⟨x-a,by omega,by rwa [Nat.add_sub_of_le l],fun j t=>g _ (by omega) (by omega)⟩

theorem oddSide (s : Size a c) (f : TwoFans a c i P)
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

end
end MiddlePass
