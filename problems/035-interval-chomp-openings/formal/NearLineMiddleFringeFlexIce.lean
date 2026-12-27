import NearLineMiddleFringeFlexRight
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex
open Anchor.Gap
structure Ice (a c y : Nat) (P : Board) extends Frame a c P where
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
  right : Run P (a+(y+1)) (a+(c-3))
  c0 : P (2*a)
  c1 : P (2*a+1)
  cp : pairs P (2*a+2) (2*a+(y-2))
  roof : ∀ z,P z → z<2*a+(y-2)

structure Fire (a c h y t : Nat) (P : Board) extends Frame a c P where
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
  endB : Run P (a+(y+1)) (a+(c-3))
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

theorem Ice.whole (f : Ice a c y P) : pairs P (2*a) (2*a+(y-2)) :=
  wholeRow f.c0 f.c1 f.cp

theorem Ice.ec (s : Size a c) (f : Ice a c y P) : T a P a%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have n := f.whole.even (by omega)
  have v := Gap.add P (l:=2*a) (j:=2*a+(y-2)) (r:=2*a+a) (by omega) (by omega)
  have m : pop P (2*a+(y-2)) (2*a+a)=0 := pop0 fun z l _ p=>by have := f.roof z p;omega
  unfold T;omega

theorem Ice.keepPair (s : Size a c) (f : Ice a c y P) (p : P i) (q : P (i+1))
    (range : (a+2≤i ∧ i+1<a+(y-2) ∧ i%2=(a+2)%2) ∨
             (a+(y+1)≤i ∧ i+1<a+(c-3) ∧ Run (duo a c P i (i+1)) (a+(y+1)) (a+(c-3)))) :
    Ice a c y (duo a c P i (i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.top,f.even,?_,?_,
    fun p=>f.last p.1.1,?_,?_,?_,?_,fun p=>f.none p.1.1,?_,?_,?_,?_,?_,?_,fun z p=>f.roof z p.1.1⟩
  · have n := duoCount (l:=a) (r:=2*a) (a:=a) p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    unfold above at *;omega
  · unfold H;rw [popEq (Q:=P) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))];exact f.high
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b0
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b1
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guard
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.stop
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.edge
  · rcases range with d|d
    · exact f.left.drop (i:=i) (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) d.2.2
    exact f.left.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  · rcases range with d|d
    · exact runEq f.right (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
    exact d.2.2
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c1
  rcases range with d|d
  · apply f.cp.restrict (i:=i+a) (by omega) _ (by omega)
    intro z l r
    rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  exact f.cp.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))

theorem Ice.start (s : Size a c) (ol : OriginLaw a c) (f : Ice a c y P) :
    pair a c P a (a+1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  apply both f.b0 f.b1 (by omega) (by omega) (by omega)
  let Q := duo a c P a (a+1)
  have am : ∀ z,Q z → z<2*a := by
    intro z p;have := f.roof z p.1.1; have t:=p.1.2;unfold D at t;omega
  obtain ⟨b,m,e⟩:=pairStart s (i:=y-2) (P:=Q) (by omega) (by omega) (by omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guard)
    (f.left.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)))
    (fun p=>p.1.2 (.inl rfl)) (fun p=>p.2 (.inl rfl))
  refine ol.far (duoFrame f.toFrame (by omega) (by omega)) (fun z p=>by have := am z p;omega)
    (fun z p _=>by have := am z p;omega) ?_ ?_ m e
  · have n := duoCount (l:=a) (r:=2*a) (a:=a) f.b0 f.b1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    unfold above at *;omega
  unfold F;rw [pop0 (fun z l _ p=>by have := am z p;omega)]

theorem Ice.gate (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Ice a c y P) :
    won a c (cut a c P (a+(y-2))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  let Q := duo a c P (a+(y-2)) (2*a+1)
  have roof : ∀ z,Q z → z<2*a+(y-2) := fun z p=>f.roof z p.1.1
  have b0 : Q a := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b0
  have b1 : Q (a+1) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b1
  have c0 : Q (2*a) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0
  have c1 : ¬Q (2*a+1) := fun p=>p.2 (.inl rfl)
  have g : pairs Q (2*a+2) (2*a+(y-2)) :=
    f.cp.byEq (by omega) fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have d : pairs Q (2*a+2) (2*a+k a c) := by
    intro i l u e
    by_cases r : i<2*a+(y-2)
    · exact g i l r e
    exact iff_of_false (fun p=>by have := roof _ p;omega) (fun p=>by have := roof _ p;omega)
  apply done (survives (a:=a) (c:=c) f.c1 (by omega) (by omega))
  apply Pen.ret s ll hl tl ol (b:=1) (w:=2) (P:=Q)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),fun z p=>by have := roof z p;omega,
    rfl,by omega,by omega,?_,fun p=>f.last p.1.1,b0,c0,b1,?_,?_,?_,?_,?_,?_⟩
  · have n : above a (cut a c P (a+(y-2)))+1=above a P :=
      dPop (by omega) (by omega) (by omega) f.guard
    unfold above at *;unfold Q duo;rw [cPop (by omega) (.inr (by omega))];omega
  · intro _ _ _;omega
  · unfold U
    rw [popfull (fun z l u=>by rcases show z=a ∨ z=a+1 by omega with rfl|rfl <;> assumption)]
    omega
  · unfold H;rw [popEq (Q:=P) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))];exact f.high
  · intro i l u e
    have one : pop Q (2*a) (2*a+1)=1 := by rw [popfull (fun z _ _=>by rw [show z=2*a by omega];exact c0)];omega
    have two : pop Q (2*a) (2*a+2)=1 := by rw [pop,ite_eq_left (by omega),bit0 c1];omega
    unfold T at e
    have li : 2≤i := by
      by_cases n : i=1
      · subst i;omega
      omega
    rw [Gap.add _ (j:=2*a+2) (by omega) (by omega)] at e
    obtain ⟨_,_,_,p,q⟩:=arc (i:=2*a+i) (by omega) (by omega) (by omega) d (by omega)
    rw [show 2*a+i-1=2*a+(i-1) by omega] at p
    exact ⟨by omega,by omega,p,q,by omega,.inr (by omega)⟩
  · unfold F;rw [pop0 (fun z l _ p=>by have := roof z p;omega)]
  intro _ _ _ j r;have := roof _ r.2;omega
end Flex
end
end NearPass.Index
