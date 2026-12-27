import NearLineMiddlePassParity
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x i b v : Nat} {P : Board}


theorem fullCount (s : Size a c) (h : Frame a c P) (u : x<c-1) :
    ground a (cut a c P x)%2=1 := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := countA s h.field h.base
  have := ground_one (by omega : x<a) (h.base x (by omega) (.inl (by omega))) c
  omega

theorem rowShape (s : Size a c) (_u : x<c-1) (p : cut a c P x i) :
    i<a+x ∨ (a+k a c+x≤i ∧ i<2*a) ∨ (2*a≤i ∧ i<2*a+x) := by
  have := s.width;have := s.offset
  have := p.2;unfold D at this
  unfold k;omega

theorem survivesB (s : Size a c) (_u : x<c-1)
    (l : a≤i) (t : i<a+x) : cut a c P x i ↔ P i := by
  have := s.width;have := s.offset
  exact and_iff_left (by unfold D;omega)

theorem survivesH (s : Size a c) (_u : x<c-1)
    (l : a+k a c+x≤i) (t : i<2*a) : cut a c P x i ↔ P i := by
  have := s.width;have := s.offset
  unfold k at l
  exact and_iff_left (by unfold D;omega)

theorem survivesC (s : Size a c) (_u : x<c-1)
    (l : 2*a≤i) (t : i<2*a+x) : cut a c P x i ↔ P i := by
  have := s.width;have := s.offset
  exact and_iff_left (by unfold D;omega)

theorem matchMin (s : Size a c) (u : x<c-1) (t : b<x) :
    MinB a (cut a c P x) b ↔ MinB a P b :=
  and_congr (survivesB s u (by omega) (by omega))
    (forall_congr' fun _=>imp_congr_right fun _=>not_congr (survivesB s u (by omega) (by omega)))

theorem noUpper (s : Size a c) (h : Frame a c P) (u : x<c-1) (e : T a P x=0) :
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

theorem noUpperAfter (s : Size a c) (h : Frame a c P) (u : x<c-1)
    (l : k a c≤i) (v : i<a) : TwoFans a c x (duo a c P x i) := by
  have := s.width;have := s.offset
  refine ⟨(h.field.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _),u,?_⟩
  intro z p
  rcases rowShape s u p.1 with t|t|t
  · exact .inl t
  · exact .inr t
  have := p.2;unfold D at this;unfold k at l;omega

theorem truncation (s : Size a c) (h : Frame a c P) (u : x<c-1)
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

end
end NearPass
