import EightHeadFans

namespace EightHeadCore
open Interval
open Rim hiding ground
open MiddlePass
noncomputable section
variable {a c x y i j b v r t z : Nat} {P : Board}
set_option maxHeartbeats 1000000

-- MiddlePassRow with the lower offset bound relaxed to eight.
theorem fullCount (s : Range a c) (h : Frame a c P) (u : x<c-1) :
    ground a (cut a c P x)%2=1 := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := countA s h.field h.base
  have := ground_one (by omega : x<a) (h.base x (by omega) (.inl (by omega))) c
  omega

theorem rowShape (s : Range a c) (_u : x<c-1) (p : cut a c P x i) :
    i<a+x ∨ (a+k a c+x≤i ∧ i<2*a) ∨ (2*a≤i ∧ i<2*a+x) := by
  have := s.width;have := s.offset
  have := p.2;unfold D at this
  unfold k;omega

theorem survivesB (s : Range a c) (_u : x<c-1)
    (l : a≤i) (t : i<a+x) : cut a c P x i ↔ P i := by
  have := s.width;have := s.offset
  exact and_iff_left (by unfold D;omega)

theorem survivesH (s : Range a c) (_u : x<c-1)
    (l : a+k a c+x≤i) (t : i<2*a) : cut a c P x i ↔ P i := by
  have := s.width;have := s.offset
  unfold k at l
  exact and_iff_left (by unfold D;omega)

theorem survivesC (s : Range a c) (_u : x<c-1)
    (l : 2*a≤i) (t : i<2*a+x) : cut a c P x i ↔ P i := by
  have := s.width;have := s.offset
  exact and_iff_left (by unfold D;omega)

theorem matchMin (s : Range a c) (u : x<c-1) (t : b<x) :
    MinB a (cut a c P x) b ↔ MinB a P b :=
  and_congr (survivesB s u (by omega) (by omega))
    (forall_congr' fun _=>imp_congr_right fun _=>not_congr (survivesB s u (by omega) (by omega)))

theorem noUpper (s : Range a c) (h : Frame a c P) (u : x<c-1) (e : T a P x=0) :
    goodAt a c off P x ↔ LowTest a c P x := by
  have := s.width;have := s.offset
  have v := fullCount s h u
  have b : TwoFans a c x (cut a c P x) := by
    refine ⟨h.field.cutAt (Nat.zero_le _),u,?_⟩
    intro i p
    rcases rowShape s u p with g | g | g
    · exact .inl g
    · exact .inr g
    have l := monoPop (l:=2*a) P (show i+1≤2*a+x by omega)
    unfold T at e
    rw [pop,ite_eq_left g.1,bit1 p.1] at l
    omega
  have w : U a (cut a c P x) x=U a P x := popEq (fun _ l t=>survivesB s u l t)
  have z : H a c (cut a c P x) x=H a c P x := popEq (fun _ l t=>survivesH s u l t)
  rw [goodAt,and_iff_right (h.base x (by omega) (.inl (by omega))),fanRule s _ _ b,w,z,v,LowTest,e]
  simp only [show ¬1%2=0 by decide,false_and,false_or,Nat.zero_mod,show ¬0=1 by decide,
    and_false,or_false,true_and]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply exists_congr;intro b;apply and_congr_right;intro j
  rw [matchMin s u j,eq_comm]

theorem noUpperAfter (s : Range a c) (h : Frame a c P) (u : x<c-1)
    (l : k a c≤i) (v : i<a) : TwoFans a c x (duo a c P x i) := by
  have := s.width;have := s.offset
  refine ⟨(h.field.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _),u,?_⟩
  intro z p
  rcases rowShape s u p.1 with t|t|t
  · exact .inl t
  · exact .inr t
  have := p.2;unfold D at this;unfold k at l;omega

theorem truncation (s : Range a c) (h : Frame a c P) (u : x<c-1)
    (l : k a c≤i) (v : i<a) :
    cut a c P x i ∧ ground a (duo a c P x i)%2=0 ∧ U a (duo a c P x i) x=U a P x ∧
    H a c (duo a c P x i) x=pop P (a+k a c+x) (a+i) := by
  have := s.width;have := s.offset
  unfold k at l
  have p : cut a c P x i := survives (h.base _ v (.inr l)) (by omega) (by omega)
  have w := fullCount s h u
  have q := ground_one v p c
  refine ⟨p,by unfold duo;omega,?_,?_⟩
  · apply popEq;intro z j t
    unfold duo
    rw [cut,and_iff_left (by unfold D;omega),survivesB s u j t]
  unfold H
  by_cases e : k a c+x≤i
  · rw [Gap.add _ (j:=a+i) (by omega) (by omega),
      pop0 (l:=a+i) (by intro z j t f;apply f.2;unfold D;omega),Nat.add_zero]
    apply popEq;intro z j t
    unfold duo
    rw [cut,and_iff_left (by unfold D;omega),survivesH s u j (by omega)]
  rw [pop0 (P:=P) (by intro z j t;omega),pop0 (by intro z j t f;apply f.2;unfold D;omega)]


-- MiddlePassLowCut with the lower offset bound relaxed to eight.
theorem oddU (s : Range a c) (h : Frame a c P) (u : x<c-1)
    (w : goodAt a c off P x) : U a P x%2=1 := by
  have := s.width;have := s.offset
  have j : k a c<a := by unfold k;omega
  obtain ⟨p,g,m,t⟩ := truncation s h u (Nat.le_refl _) j
  by_cases e : U a P x%2=1
  · exact e
  apply False.elim
  apply (recursion.mp w.2).2
  refine ⟨_,p,(fanRule s _ _ (noUpperAfter s h u (Nat.le_refl _) j)).mpr (.inl ⟨g,
    by rw [m];omega,?_⟩)⟩
  rw [t,pop0 (by intro z l r;omega)]

theorem forcedB (s : Range a c) (h : Frame a c P) (u : x<c-1)
    (t : T a P x≠0) : P a ∧ 0<x := by
  have := s.width;have := s.offset
  obtain ⟨z,l,v,p⟩ := popPoint t
  exact ⟨h.field.2.2 _ p _ (.inr (by omega)) (by unfold D;omega),by omega⟩

theorem forced (s : Range a c) (h : Frame a c P) (u : x<c-1)
    (t : T a P x≠0) (w : goodAt a c off P x) : onlyLast a c x P := by
  have := s.width;have := s.offset
  obtain ⟨v,x₀⟩ := forcedB s h u t
  intro z l r p
  by_cases e : z=2*a-1
  · exact e
  have non : H a c P x≠0 := by
    intro q
    have j := monoPop (l:=a+k a c+x) P (show z+1≤2*a by omega)
    rw [pop,ite_eq_left l,bit1 p] at j
    unfold H at q;omega
  obtain ⟨m,d,g,y,j⟩ := popMin non
  have m₀ : m≤z := Nat.le_of_not_lt (fun e=>j z l e p)
  let i := m+1-a
  have i₀ : k a c≤i := by unfold i;omega
  have i₁ : i<a := by unfold i;omega
  obtain ⟨q,n,b,r'⟩ := truncation s h u i₀ i₁
  have t : H a c (duo a c P x i) x=1 := by
    rw [r']
    apply popSingle d (by unfold i;omega) y
    intro z l u p
    unfold i at u
    exact Classical.byContradiction fun e=>j z l (by omega) p
  have ma : MinB a (duo a c P x i) 0 := by
    refine ⟨?_,fun j r=>by omega⟩
    unfold k at i₀
    exact survives ((survivesB s u (by omega : a≤a) (by omega)).mpr v) (by omega) (by omega)
  exact False.elim ((recursion.mp w.2).2 ⟨_,q,(fanRule s _ _ (noUpperAfter s h u i₀ i₁)).mpr
    (.inr ⟨by rw [b,oddU s h u w],by rw [t],0,x₀,ma,n⟩)⟩)

theorem towerFrame (s : Range a c) (h : Frame a c P) (u : x<c-1)
    (l : onlyLast a c x P) : Tower a c (cut a c P x) := by
  refine ⟨h.field.cutAt (Nat.zero_le _),?_⟩
  intro z p
  rcases rowShape s u p with t|t|t
  · exact .inl (by omega)
  · exact .inr (.inl (l z t.1 t.2 p.1))
  exact .inr (.inr (by omega))

theorem countBC (s : Range a c) (u : x<c-1) (P : Board) :
    lowB a c (cut a c P x)=U a P x ∧ lowC a c (cut a c P x)=T a P x := by
  have := s.width;have := s.offset
  unfold lowB lowC U T
  rw [Gap.add _ (l:=a) (j:=a+x) (by omega) (by omega),pop0 (l:=a+x)
    (by intro z l r p;apply p.2;unfold D;omega),
    Gap.add _ (l:=2*a) (j:=2*a+x) (by omega) (by omega),pop0 (l:=2*a+x)
    (by intro z l r p;apply p.2;unfold D;omega),Nat.add_zero,Nat.add_zero]
  exact ⟨popEq (fun _ t r=>survivesB s u t r), popEq (fun _ t r=>survivesC s u t r)⟩


-- MiddlePassLow with the lower offset bound relaxed to eight.
theorem uniqueLast (s : Range a c) (_u : x<c-1) (k' : P (2*a-1))
    (v : H a c P x=1) : onlyLast a c x P := by
  have := s.width;have := s.offset
  unfold H k at v
  intro z l r p
  unfold k at l
  by_cases e : z=2*a-1
  · exact e
  have h := monoPop (l:=a+(a+1-c)+x) P (show z+1≤2*a-1 by omega)
  rw [pop,ite_eq_left l,bit1 p] at h
  have g : a+(a+1-c)+x≤2*a-1 := by omega
  have f : pop P (a+(a+1-c)+x) (2*a-1+1)=1 := by
    rw [show 2*a-1+1=2*a by omega,v]
  rw [pop,ite_eq_left g,bit1 k'] at f
  omega

theorem lowLaw (s : Range a c) : LowLaw a c := by
  intro P h x u
  by_cases e : T a P x=0
  · exact noUpper s h u e
  have := s.width;have := s.offset
  have n := fullCount s h u
  obtain ⟨v,x₀⟩ := forcedB s h u e
  have v' : cut a c P x a := (survivesB s u (by omega) (by omega)).mpr v
  have l : a+k a c+x≤2*a-1 := by unfold k;omega
  obtain ⟨j,r⟩ := countBC s u P
  constructor
  · intro w
    have b := forced s h u e w
    have m : Quiet a c (cut a c P x) := by
      apply Classical.byContradiction
      intro no
      obtain ⟨z,p,t⟩ := towerExit s (towerFrame s h u b) (.inl v') no
      exact (recursion.mp w.2).2 ⟨_,p,towerWin s ((towerFrame s h u b).down z) t⟩
    rcases m with q|⟨g,_,d,y,t⟩
    · have := q.2.1;omega
    have f : H a c P x=1 := popSingle l (by omega) g.1 b
    have w' : cut a c P x (2*a) := by
      rcases digit (cut a c P x) (2*a) with w|w
      · exact w.2
      have := w.1; omega
    exact ⟨by omega,by omega,.inr ⟨w'.1,by omega,f,g.1⟩⟩
  rintro ⟨t,_,⟨m,_⟩|⟨k,y,b,g⟩⟩
  · exact False.elim (e m)
  have q := towerFrame s h u (uniqueLast s u g b)
  have v₀ := bit1 ((survivesC s u (by omega : 2*a≤2*a) (by omega)).mpr k)
  exact ⟨h.base _ (by omega) (.inl (by omega)),towerWin s q
    (.inr ⟨(survivesH s u l (by omega)).mpr g,v',by omega,by omega,by omega⟩)⟩

#print axioms lowLaw
end
end EightHeadCore
