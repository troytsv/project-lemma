import NearLineMiddleAnchorGapWideMate
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Cool (a c y : Nat) (P : Board) extends Frame a c P where
  low : 6≤y
  top : y≤c-4
  even : y%2=0
  eb : above a P%2=0
  high : H a c P 2%2=1
  last : ¬P (2*a-1)
  b0 : P a
  b1 : P (a+1)
  guard : P (a+(y-2))
  stop : P (a+(y-1))
  none : ¬P (a+y)
  edge : P (a+(c-3))
  left : pairs P (a+2) (a+(y-2))
  right : pairs P (a+(y+1)) (a+(c-3))
  c0 : P (2*a)
  c1 : P (2*a+1)
  cp : pairs P (2*a+2) (2*a+(y-2))
  roof : ∀ z,P z → z<2*a+(y-2)

structure Hot (a c h y t : Nat) (P : Board) extends Frame a c P where
  low : 3≤h
  odd : h%2=1
  span : h+3≤y
  even : y%2=0
  lt : y<t
  top : t<c-2
  prefixB : ∀ i,i<h → P (a+i)
  first : ¬P (a+h)
  mid : pairs P (a+(h+1)) (a+(y-2))
  pre : P (a+(y-2)) ∧ P (a+(y-1))
  second : ¬P (a+y)
  endB : pairs P (a+(y+1)) (a+(c-3))
  edge : P (a+(c-3))
  mB : P (a+(c-1))
  high : H a c P 2%2=1
  eb : above a P%2=1
  last : ¬P (2*a-1)
  c0 : P (2*a)
  c1 : P (2*a+1)
  cp : pairs P (2*a+2) (2*a+(h-1))
  tip : P (2*a+(h-1))
  near : ∀ z,2*a+h≤z → z<2*a+k a c → ¬ P z
  far : ∀ z,2*a+k a c≤z → P z → 2*a+k a c+y≤z ∧ z<2*a+k a c+t
  count : F a c P%2=1

theorem wholeRow (q : P (2*a)) (r : P (2*a+1)) (m : pairs P (2*a+2) (2*a+i)) :
    pairs P (2*a) (2*a+i) := by
  intro j l u e
  by_cases b : j=2*a
  · subst j;exact ⟨fun _=>r,fun _=>q⟩
  exact m j (by omega) u (by omega)

theorem firstRowGap (q : P (2*a)) (u : ¬P (2*a+b)) (v : b%2=0)
    (m : pairs P (2*a) (2*a+b)) :
    ∃ i,0<i ∧ i≤b ∧ i%2=0 ∧ (∀ j,j<i → P (2*a+j)) ∧ ¬P (2*a+i) := by
  let I : Board := fun j=>¬P (2*a+j)
  obtain ⟨i,_,l,p,r⟩:=popMin (show pop I 0 (b+1)≠0 from fun z=>popVoid z (by omega) (by omega) (show I b from u))
  have full : ∀ j,j<i → P (2*a+j) := fun j g=>Classical.byContradiction (r j (by omega) g)
  have n : i≠0 := fun h=>p (by subst i;exact q)
  refine ⟨i,by omega,by omega,?_,full,p⟩
  by_cases e : i%2=0
  · exact e
  have w := m (2*a+(i-1)) (by omega) (by omega) (by omega)
  rw [show 2*a+(i-1)+1=2*a+i by omega] at w
  exact False.elim (p (w.mp (full _ (by omega))))

theorem Cool.whole (f : Cool a c y P) : pairs P (2*a) (2*a+(y-2)) :=
  wholeRow f.c0 f.c1 f.cp

theorem Cool.ec (s : Size a c) (f : Cool a c y P) : T a P a%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have n := f.whole.even (by omega)
  have v := Gap.add P (l:=2*a) (j:=2*a+(y-2)) (r:=2*a+a) (by omega) (by omega)
  have m : pop P (2*a+(y-2)) (2*a+a)=0 := pop0 fun z l _ p=>by have := f.roof z p;omega
  unfold T;omega
end
end NearPass.Anchor.Gap
