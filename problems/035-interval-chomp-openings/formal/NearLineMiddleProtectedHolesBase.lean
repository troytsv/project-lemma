import NearLineMiddleProtectedTwoClose
import NearLineMiddleProtectedTarget
import NearLineMiddlePassOrigin
import NearLineMiddleHallClose
import NearLineMiddlePassCritical
namespace NearPass.Band.Holes
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z d w v h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Shape (a c d : Nat) (P : Board) : Prop extends Frame a c P where
  mode : d≤1
  bound : ∀ z, P z → z<3*a
  b0 : P a
  b1 : P (a+1)
  low : pairs P (a+2) (a+(c-2))
  high : ∀ z, a+(c-2)≤z → z<2*a → P z
  c0 : P (2*a)
  c1 : ¬P (2*a+1)
  first : pairs P (2*a+2) (2*a+2*(c-1))
  mid : pop P (2*a+2*(c-1)) (2*a+k a c+d)%2=0
  head : P (2*a+k a c+d) ↔ P (2*a+k a c+2)
  skip : d=0 → ¬P (2*a+k a c+1)
  guard : d=0 → P (2*a+k a c+2) → P (a+2)
  tail : pairs P (2*a+k a c+3) (3*a)

namespace Shape

theorem early (s : Size a c) (u : Shape a c d P) (v : 2≤t)
    (h : t≤2*(c-1)) (e : t%2=0) : T a P t%2=1 := by
  have := s.width; have := s.offset
  have m := (u.first.sub (Nat.le_refl (2*a+2)) (show 2*a+t≤2*a+2*(c-1) by omega)
    rfl).even (by omega)
  unfold T;rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
    popSingle (r:=2*a+2) (by omega) (by omega) u.c0 (by
      intro z b t p;by_cases h : z=2*a+1
      · exact False.elim (u.c1 (h ▸ p))
      omega)]
  omega

theorem lowEven (s : Size a c) (u : Shape a c d P) : U a P (c-2)%2=0 := by
  have := s.offset;have := s.even
  have m := u.low.even (by omega)
  unfold U;rw [Gap.add _ (j:=a+2) (by omega) (by omega),
    popfull (r:=a+2) (by
      intro z h r;rcases show z=a ∨ z=a+1 by omega with rfl|rfl
      · exact u.b0
      exact u.b1)]
  omega

theorem oddB (s : Size a c) (u : Shape a c d P) : above a P%2=1 := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have m := u.lowEven s;unfold U at m
  unfold above;rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega),popfull u.high];omega

theorem free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (u : Shape a c d P) :
    AFree a c P := by
  have := s.width;have := s.offset;have := u.lowEven s
  apply classify s ll hl u.toFrame
  · rintro x v ⟨e,_,⟨_,m,_,mi,o⟩|⟨_,_,g,w⟩⟩
    · exact mi.2 0 (by omega) u.b0
    by_cases i : x=c-2
    · subst x;omega
    have p := u.high (2*a-2) (by omega) (by omega)
    have n : cut a c P (2*a-1) (2*a-2) := survives p (by omega) (by omega)
    have q := dPop (a:=a) (c:=c) (l:=a+k a c+x) (r:=2*a) (by omega)
      (by unfold k;omega) (by omega) w
    unfold H at g
    exact popVoid (show pop (cut a c P (2*a-1)) (a+k a c+x) (2*a)=0 by omega)
      (by unfold k;omega) (by omega) n
  intro y _ h
  have := h.shortOdd; omega

end Shape
#print axioms Shape.free
end
end NearPass.Band.Holes
