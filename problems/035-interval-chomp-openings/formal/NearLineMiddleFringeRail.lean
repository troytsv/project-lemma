import NearLineMiddleFringeNickJoin
import NearLineMiddleAnchorGapThird
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


structure Rail (a c r : Nat) (P : Board) : Prop extends Frame a c P where
  pos : 1≤r
  top : r≤c-7
  front : ∀ z,a≤z → z<a+r → P z
  gap : ¬P (a+r)
  tail : ∀ z,a+(c-6)≤z → z<a+(c-3) → P z
  blank : ¬P (a+(c-3))
  high : ∀ z,a+2*(c-1)+1≤z → z<2*a → P z
  count : above a P%2=r%2
  short : U a P (c-2)%2=(r+1)%2
  row : ∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+r)
  d0 : ¬P (3*a)
  roof : ∀ z,P z → z<3*a+r

structure Still (a c r : Nat) (P : Board) : Prop extends Rail a c r P where
  even : r%2=0
  aligned : pairs P a (a+(c-4))
  block : pairs P (3*a+1) (3*a+(r-1))
  edge : ¬P (3*a+(r-1))

structure Tilt (a c h r : Nat) (P : Board) : Prop extends Rail a c r P where
  low : 3≤h
  upper : h≤c-7
  odd : h%2=1
  mode : r%2=1
  rh : r=h ∨ r+4≤h
  shifted : pairs P (a+1) (a+h)
  guard : P (a+(h-2))
  stop : ¬P (a+h)
  aligned : pairs P (a+(h+1)) (a+(c-4))
  block : pairs P (3*a+1) (3*a+min r (h-2))
  edge : r=h → P (3*a+(h-2)) ∧ ¬P (3*a+(h-1))

def RailForm (a c : Nat) (P : Board) := (∃ r, Still a c r P) ∨ ∃ h r, Tilt a c h r P

theorem Rail.col (s : Size a c) (u : Rail a c r P) (e:i<r) : P (2*a+i) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top
  exact (u.row _ (by omega) (by omega)).mpr (by omega)

theorem Rail.last (s : Size a c) (u : Rail a c r P) : P (2*a-1) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top
  exact u.high _ (by omega) (by omega)

theorem Rail.ct (s : Size a c) (u : Rail a c r P) (d:i≤a) : T a P i=min i r :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top
  unfold T
  rw [NearRim.popAdd _ (j:=2*a+min i r) (by omega) (by omega),
    popfull (by intro z b v;rw [u.row _ b (by omega)];omega),
    pop0 (l:=2*a+min i r) (by intro z b v;rw [u.row _ (by omega) (by omega)];omega)]
  omega

theorem Rail.free (s : Size a c) (u : Rail a c r P) : AFree a c P :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top
  apply LowC.aQuiet s (lowLaw s) (Table.highRule s) u.toFrame (u.front _ (by omega) (by omega))
  intro i v e q
  by_cases b:i=c-2
  · subst i;have :=u.short;rw [u.ct s (by omega)];omega
  have :=LowC.oneAt (u.high (2*a-2) (by omega) (by omega)) (l:=a+k a c+i) (r:=2*a)
    (by omega) (by omega) (by omega) (by omega) e q
  omega

end
end NearPass.Index
