import EightHeadGround

namespace EightHeadCore
open Interval
open Rim hiding ground
open MiddlePass
noncomputable section
variable {a c x y i j b v r t z : Nat} {P : Board}
set_option maxHeartbeats 1000000

-- MiddlePassTower with the lower offset bound relaxed to eight.
theorem calcB (s : Range a c) (p : P x) (l : a≤x) (u : x<a+(c-2)) :
    lowB a c (cut a c P x)+1=lowB a c P := by
  have := s.width; have := s.offset
  exact dPop (a:=a) (by omega) l u p

theorem calcC (s : Range a c) (p : P x) (l : 2*a≤x) (u : x<2*a+(c-2)) :
    lowC a c (cut a c P x)+1=lowC a c P := by
  have := s.width; have := s.offset
  exact dPop (a:=a) (by omega) l u p

theorem clearAB (s : Range a c) (b : Tower a c P)
    (u : ¬P (2*a-1)) (l : ground a P%2=1) : Exit a c P := by
  have := s.width; have := s.offset
  by_cases k : P 0
  · refine ⟨0,k,.inl ⟨fun t=>u t.1,by have := ground_one (show 0<a by omega) k c;omega,?_,?_⟩⟩
      <;> (first | unfold lowB | unfold lowC) <;> rw [pop0 (by intro z i j t;apply t.2;unfold D;omega)]
  obtain ⟨x,_,r,p⟩ := popPoint (show pop P 0 a≠0 by unfold ground at l;omega)
  refine ⟨x,p,.inl ⟨fun t=>u t.1,by have := ground_one r p c;omega,?_,?_⟩⟩
  all_goals
    first | unfold lowB | unfold lowC
    rw [pop0 (by
      intro z i j t
      exact k (b.field.2.2 z t.1 _ (.inl (by omega)) (by unfold D;omega)))]

theorem flatExit (s : Range a c) (b : Tower a c P)
    (u : ¬P (2*a-1)) (t : ¬Quiet a c P) : Exit a c P := by
  have := s.width; have := s.offset
  by_cases l : ground a P%2=0
  · by_cases f : lowB a c P%2=0
    · have v : lowC a c P%2≠0 := fun w=>t (.inl ⟨u,l,f,w⟩)
      obtain ⟨x,i,j,p⟩ := popPoint (show pop P (2*a) (2*a+(c-2))≠0 by unfold lowC at v;omega)
      have := calcC s p i j
      have k : lowB a c (cut a c P x)=lowB a c P := cPop (by omega) (by omega)
      exact ⟨x,p,.inl ⟨fun h=>u h.1,by rw [ground_zero (by omega)];exact l,by omega,by omega⟩⟩
    by_cases k : P a
    · have := calcB s k (Nat.le_refl _) (by omega)
      refine ⟨a,k,.inl ⟨fun h=>u h.1,by rw [ground_zero (by omega)];exact l,by omega,?_⟩⟩
      unfold lowC;rw [pop0 (by intro z i j q;apply q.2;unfold D;omega)]
    obtain ⟨x,i,j,p⟩ := popPoint (show pop P a (a+(c-2))≠0 by unfold lowB at f;omega)
    have := calcB s p i j
    refine ⟨x,p,.inl ⟨fun h=>u h.1,by rw [ground_zero i];exact l,by omega,?_⟩⟩
    unfold lowC
    rw [pop0 (by intro z i j q;exact k (b.field.2.2 z q.1 _ (.inr (by omega)) (by unfold D;omega)))]
  exact clearAB s b u (by omega)


-- MiddlePassSpare with the lower offset bound relaxed to eight.
theorem takeOne (s : Range a c) (v : P a)
    (k : P (2*a-1)) (p : P 1) (h : ground a P%2≠bit P (2*a)) :
    Exit a c P := by
  have := s.width;have := s.offset
  have h₀ : cut a c P 1 a := survives v (by omega) (by omega)
  have f : lowB a c (cut a c P 1)=1 := by
    apply popSingle (by omega) (by omega) h₀
    intro z i j t;have := t.2;unfold D at this;omega
  have e : cut a c P 1 (2*a) ↔ P (2*a) := and_iff_left (by unfold D;omega)
  have q : bit (cut a c P 1) (2*a)=bit P (2*a) := by unfold bit;rw [propext e]
  have j : lowC a c (cut a c P 1)=bit P (2*a) := by
    rcases digit P (2*a) with t|t
    · rw [t.1]
      apply popSingle (by omega) (by omega) (e.mpr t.2)
      intro z i j r; have := r.2;unfold D at this;omega
    rw [t.1]; apply pop0
    intro z i j r; have := r.2; unfold D at this
    exact t.2 ((show z=2*a by omega) ▸ r.1)
  have := ground_one (show 1<a by omega) p c
  refine ⟨1,p,.inr ⟨⟨k,by unfold D;omega⟩,h₀,by rw [f],?_,?_⟩⟩ <;>
    rcases digit P (2*a) with t|t <;> have := t.1 <;> omega

theorem useSpare (s : Range a c) (b : Tower a c P) (v : P a)
    (k : P (2*a-1)) (h : ground a P%2=1) (u : lowB a c P%2=1)
    (t : ¬P (2*a)) : Exit a c P := by
  have := s.width; have := s.offset
  by_cases j : P 1
  · exact takeOne s v k j (by rw [bit0 t];omega)
  have eq : tip a c (c-2) = 2*a-1 := by unfold tip MiddlePass.k;omega
  have star : Star a c (c-2) P := by
    refine ⟨b.field,by omega,?_,eq.symm ▸ k⟩
    intro z p
    rcases b.span _ p with g|g|g
    · exact .inl g
    · exact .inr (g.trans eq.symm)
    have l : z≠2*a := fun e=>t (e ▸ p)
    exact False.elim (j (b.field.2.2 _ p _ (.inl (by omega)) (by unfold D;omega)))
  obtain ⟨x,p,w,g,r,q⟩ := truncate s star h u v
  have f := w.far;rw [eq] at f
  have l : lowC a c (cut a c P x)=0 := by
    apply pop0
    intro z i j k
    have := w.within _ k;omega
  have h₀ : ¬cut a c P x (2*a) := fun u=>t u.1
  exact ⟨x,p,.inr ⟨f,q,r,by rw [g,bit0 h₀],by rw [l,bit0 h₀]⟩⟩

theorem removeTop (s : Range a c) (k : P (2*a-1))
    (h : ground a P%2=0) (e : lowB a c P%2=0) (f : lowC a c P%2=0) : Exit a c P := by
  have := s.width; have := s.offset
  have v : lowB a c (cut a c P (2*a-1))=lowB a c P := cPop (by omega) (by omega)
  have u : lowC a c (cut a c P (2*a-1))=lowC a c P := cPop (by omega) (by omega)
  exact ⟨_,k,.inl ⟨fun p=>p.2 (.inl rfl),by rw [ground_zero (by omega)];exact h,
    by rw [v,e],by rw [u,f]⟩⟩

theorem trimHigh (s : Range a c) (b : Tower a c P) (k : P (2*a-1))
    (h : ground a P%2=1) (e : lowB a c P%2=0) : Exit a c P := by
  have := s.width;have := s.offset
  have p : P (a+1-c) := b.field.2.2 _ k _ (.inr (by omega)) (by unfold D;omega)
  have u : lowB a c (cut a c P (a+1-c))=lowB a c P := cPop (by omega) (by omega)
  have := ground_one (by omega : a+1-c<a) p c
  refine ⟨_,p,.inl ⟨fun q=>q.2 (by unfold D;omega),by omega,by rw [u,e],?_⟩⟩
  unfold lowC; rw [pop0 (by intro z i j t;apply t.2;unfold D;omega)]


-- MiddlePassTowerExit with the lower offset bound relaxed to eight.
theorem firstB (s : Range a c) (b : Tower a c P) (u : lowC a c P≠0) : P a := by
  have := s.width;have := s.offset
  obtain ⟨z,l,j,t⟩ := popPoint u
  exact b.field.2.2 _ t _ (.inr (by omega)) (by unfold D;omega)

theorem extraC (s : Range a c) (u : lowC a c P%2≠bit P (2*a)) :
    ∃ z, 2*a<z ∧ z<2*a+(c-2) ∧ P z := by
  have := s.width;have := s.offset
  apply Classical.byContradiction; intro no
  apply u
  rcases digit P (2*a) with t|t
  · have g : lowC a c P=1 := by
      apply popSingle (by omega) (by omega) t.2
      intro z l j p
      exact Classical.byContradiction fun e=>no ⟨_,by omega,j,p⟩
    rw [g,t.1]
  have g : lowC a c P=0 := by
    apply pop0;intro z l j p
    have : z≠2*a := fun e=>t.2 (e ▸ p)
    exact no ⟨_,by omega,j,p⟩
  rw [g,t.1]

theorem adjustC (s : Range a c) (k : P (2*a-1)) (v : P a)
    (n : ground a P%2=bit P (2*a)) (u : lowB a c P%2=1)
    (w : lowC a c P%2≠bit P (2*a)) : Exit a c P := by
  have := s.width;have := s.offset
  obtain ⟨z,l,j,p⟩ := extraC s w
  have g := calcC s p (Nat.le_of_lt l) j
  have y : lowB a c (cut a c P z)=lowB a c P := cPop (by omega) (by omega)
  have e : bit (cut a c P z) (2*a)=bit P (2*a) := by rw [bits (by omega),ite_eq_right (by omega)]
  refine ⟨z,p,.inr ⟨survives k (by omega) (by omega),survives v (by omega) (by omega),
    by rw [y,u],by rw [ground_zero (by omega),n,e],?_⟩⟩
  omega

theorem shiftB (s : Range a c) (b : Tower a c P) (k : P (2*a-1))
    (h : ground a P%2=0) (u : lowB a c P%2=0) (w : lowC a c P%2=1)
    (t : ¬P (2*a)) : Exit a c P := by
  have := s.width;have := s.offset
  obtain ⟨z,l,j,p⟩ := extraC s (by rw [bit0 t];omega)
  have q : P (a+1) := b.field.2.2 _ p _ (.inr (by omega)) (by unfold D;omega)
  have := calcB s q (by omega) (by omega)
  have v := firstB s b (by omega)
  have e : bit (cut a c P (a+1)) (2*a)=0 := bit0 (fun r=>t r.1)
  refine ⟨_,q,.inr ⟨survives k (by omega) (by omega),survives v (by omega) (by omega),
    by omega,by rw [ground_zero (by omega),h,e],?_⟩⟩
  rw [e]
  unfold lowC
  rw [pop0 (by
    intro x i j r
    have : x≠2*a := fun e=>t (e ▸ r.1)
    apply r.2;unfold D;omega)]

theorem towerExit (s : Range a c) (b : Tower a c P) (l : WideExit a c P)
    (t : ¬Quiet a c P) : Exit a c P := by
  have := s.width; have := s.offset
  by_cases k : P (2*a-1)
  · by_cases e : lowB a c P%2=0
    · by_cases h : ground a P%2=0
      · by_cases f : lowC a c P%2=0
        · exact removeTop s k h e f
        by_cases r : P (2*a)
        · have v := firstB s b (by omega)
          obtain ⟨x,i,j,p,g⟩ := popOther (l:=a) (Nat.le_refl a) (by omega : a<a+(c-2)) v e
          exact takeOne s v k (b.field.2.2 _ p _ (.inl (by omega)) (by unfold D;omega))
            (by rw [bit1 r];omega)
        exact shiftB s b k h e (by omega) r
      exact trimHigh s b k (by omega) e
    have v := Or.resolve_right l e
    by_cases g : ground a P%2=bit P (2*a)
    · exact adjustC s k v g (by omega) (fun w=>t (.inr ⟨k,v,by omega,g,w⟩))
    by_cases r : P (2*a)
    · rw [bit1 r] at g
      by_cases u : lowC a c P%2=0
      · obtain ⟨z,i,j,p,d⟩ := popOther (l:=2*a) (Nat.le_refl (2*a)) (by omega : 2*a<2*a+(c-2)) r u
        exact takeOne s v k (b.field.2.2 _ p _ (.inl (by omega)) (by unfold D;omega))
          (by rw [bit1 r];omega)
      have f := calcC s r (Nat.le_refl _) (by omega)
      have y : lowB a c (cut a c P (2*a))=lowB a c P := cPop (by omega) (by omega)
      have w : bit (cut a c P (2*a)) (2*a)=0 := bit0 (fun t=>t.2 (.inl rfl))
      exact ⟨_,r,.inr ⟨survives k (by omega) (by omega),survives v (by omega) (by omega),
        by omega,by rw [ground_zero (by omega),w];omega,by omega⟩⟩
    exact useSpare s b v k (by rw [bit0 r] at g;omega) (by omega) r
  exact flatExit s b k t


-- MiddlePassTowerWin with the lower offset bound relaxed to eight.
theorem quietDown (s : Range a c) (b : Tower a c P) (t : Quiet a c P) (p : P x) :
    (¬cut a c P x (2*a-1) ∨ WideExit a c (cut a c P x)) ∧ ¬Quiet a c (cut a c P x) := by
  have := s.width; have := s.offset
  rcases t with ⟨k,n,u,f⟩|⟨k,v,u,n,f⟩
  · have l : ¬cut a c P x (2*a-1) := fun w=>k w.1
    refine ⟨.inl l,?_⟩
    rintro (⟨_,j,r,w⟩|⟨m,_⟩)
    · by_cases z : x<a
      · have := ground_one z p c;omega
      rcases b.span _ p with y|y|y
      · have := calcB s p (by omega) y;omega
      · exact k (y ▸ p)
      have := calcC s p y.1 y.2;omega
    exact l m
  by_cases z : x<a
  · have d := ground_one z p c
    by_cases j : x=0
    · subst x
      have r : lowB a c (cut a c P 0)=0 := pop0 (by intro y i l q;apply q.2;unfold D;omega)
      have m : cut a c P 0 (2*a-1) := ⟨k,by unfold D;omega⟩
      exact ⟨.inr (.inr (by omega)),by rintro (w|w);exact w.1 m;have := w.2.2.1;omega⟩
    have w : cut a c P x a := survives v (by omega) (by omega)
    refine ⟨.inr (.inl w),?_⟩
    rintro (⟨r,_,l,_⟩|⟨r,_,_,l,_⟩)
    · have t : D a c x (2*a-1) := Classical.byContradiction (fun e=>r ⟨k,e⟩)
      unfold D at t
      have q : lowB a c (cut a c P x)=lowB a c P := by
        apply popEq;intro y i j;exact and_iff_left (by unfold D;omega)
      omega
    have t := r.2;unfold D at t
    have q : bit (cut a c P x) (2*a)=bit P (2*a) := by
      unfold bit;rw [propext (show cut a c P x (2*a) ↔ P (2*a) from and_iff_left (by unfold D;omega))]
    omega
  rcases b.span _ p with y|y|y
  · have d := calcB s p (by omega) y
    have m : cut a c P x (2*a-1) := survives k (by omega) (by omega)
    exact ⟨.inr (.inr (by omega)),by rintro (w|w);exact w.1 m;have := w.2.2.1;omega⟩
  · subst x
    have t : ¬cut a c P (2*a-1) (2*a-1) := fun j=>j.2 (.inl rfl)
    have q : lowB a c (cut a c P (2*a-1))=lowB a c P := cPop (by omega) (by omega)
    exact ⟨.inl t,by rintro (w|w);have := w.2.2.1;omega;exact t w.1⟩
  have d := calcC s p y.1 y.2
  have m : cut a c P x (2*a-1) := survives k (by omega) (by omega)
  refine ⟨.inr (.inl (survives v (by omega) (by omega))),?_⟩
  rintro (w|w)
  · exact w.1 m
  obtain ⟨_,_,_,i,j⟩ := w
  rw [ground_zero (by omega)] at i
  omega

theorem towerWin (s : Range a c) (b : Tower a c P) (t : Quiet a c P) : Loss a c off P := by
  have := s.width; have := s.offset
  induction e : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine .all (fun f=>f) ?_
    intro x p
    obtain ⟨v,w⟩ := quietDown s b t p
    have j : Exit a c (cut a c P x) := v.elim
      (fun k=>flatExit s (b.down x) k w) (fun k=>towerExit s (b.down x) k w)
    obtain ⟨y,q,r⟩ := j
    refine .pick q (ih _ ?_ ((b.down x).down y) r rfl)
    exact Nat.lt_trans (dropSize a c q _ (by have := b.span _ q.1;omega))
      (e ▸ dropSize a c p _ (by have := b.span _ p;omega))

#print axioms towerWin
end
end EightHeadCore
