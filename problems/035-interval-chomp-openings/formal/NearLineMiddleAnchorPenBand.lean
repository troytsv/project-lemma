import NearLineMiddleAnchorPenFinalB
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Link (a c l x y : Nat) (P : Board) extends Shell a c l P where
  lo : 2≤x
  hi' : x≤c-1
  order : x<y
  cap : y≤a-3
  meet : y≤k a c+x
  endpt : a-3≤k a c+y
  noTip : k a c+y=a-3 → ¬P (3*a-3)

theorem Link.cols (s : Size a c) (f : Link a c l x y P)
    (z : Nat) (j : a≤z) (v : z<2*a) :
    duo a c P (a+x) (a+y) z ↔ z≠a+x ∧ z≠a+y ∧ z≠2*a-2 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  rw [duoBefore (by omega) (by omega),f.toShell.row j v];omega

theorem Link.clip (s : Size a c) (f : Link a c l x y P) (z : Nat) (b : 2*a≤z) :
    duo a c P (a+x) (a+y) z ↔ z<2*a+x ∧ P z := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have := f.lo;have := f.hi';have := f.order;have := f.meet;have := f.endpt;have := f.cap
  rw [duoEq];unfold D
  constructor
  · rintro ⟨q,e⟩
    have := f.bound z q
    by_cases h : z=3*a-3 ∧ k a c+y=a-3
    · exact False.elim (f.noTip h.2 (h.1 ▸ q))
    exact ⟨by omega,q⟩
  rintro ⟨h,q⟩;exact ⟨q,by omega⟩

theorem Link.tiny (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c)
    (ol : OriginLaw a c) (f : Link a c l x y P) (d : l<x) (w : x≤c-5)
    (g : x%2=1) (m : y=c-4 ∨ c-2≤y) :
    Loss a c off (duo a c P (a+x) (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  apply small s ll hl hh sl tl ol (l:=l) (m:=x) (y:=y)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.low,d,f.odd,g,w,f.meet,m,f.cols s,?_⟩
  intro z j;rw [f.clip s _ j];apply and_congr_right;intro u
  exact f.toShell.atC j (by omega)

theorem Link.fork (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c)
    (ol : OriginLaw a c) (f : Link a c l x y P)
    (mode : x=c-1 ∧ P (2*a+(c-3)) ∨ x=c-2 ∧ ¬P (2*a+(c-3)))
    (extra : y=a-3 ∨ l=c-5) : Loss a c off (duo a c P (a+x) (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have h : x=c-2 ∨ x=c-1 := by omega
  apply Pen.fork s ll hl hh sl tl ol (l:=l) (m:=x) (y:=y)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.hi,f.odd,h,
    f.order,f.cap,.inr extra,f.cols s,?_⟩
  intro z j;rw [f.clip s _ j]
  by_cases d : z<2*a+(c-3)
  · rw [f.toShell.atC j d];split <;> omega
  rcases mode with ⟨w,p⟩|⟨w,n⟩
  · rw [ite_eq_left w]
    rw [w]
    apply and_congr_right
    · intro b
      have g : P z := by
        by_cases r : z=2*a+(c-3)
        · rwa [r]
        rw [show z=2*a+(c-2) by omega];exact f.edge p
      exact iff_of_true g (by omega)
  rw [ite_eq_right (by omega : x≠c-1)]
  constructor
  · rintro ⟨b,p⟩
    exact False.elim (n (by rwa [show 2*a+(c-3)=z by omega]))
  intro b;omega


end
end NearPass.Anchor.Pen
