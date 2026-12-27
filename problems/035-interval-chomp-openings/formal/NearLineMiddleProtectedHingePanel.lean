import NearLineMiddleProtectedHingeSpec
import NearLineMiddleLowCClose
import NearLineMiddleAnchorBase
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC Guarded

structure Panel (a c l w t : Nat) (P : Board) : Prop extends Frame a c P where
  lt : l<c-2
  lo : c-1≤t
  hi : t≤2*c-5
  odd : t%2=1
  low : ∀ i, i<c-2 → P (a+i)
  full : ∀ i, a+k a c≤i → i<2*a → P i
  even : above a P%2=0
  right : ∀ i, 2*a≤i → i<3*a → (P i ↔ i<2*a+t ∧ i≠2*a+l)
  fourth : ∀ i, 3*a≤i → P i → i=3*a+w ∨ 3*a+(w+2)≤i ∧ i<3*a+(l-1)
  rem : l%2=1
  top : P (3*a+w)
  span : t≤c-1+w
  start : ∀ i, i<t → P (a+i)
  post : ∀ i, c-1+w<i → i<a → P (a+i)
  hole : ¬P (a+(c-1+w))
  near : 2≤w
  pair : w%2=0
  below : w<l-1
  aligned : pairs P (3*a+(w+2)) (3*a+(l-1))

theorem Panel.zone (s : Size a c) (u : Panel a c l w t P)
    (z : Nat) (p : P z) : z<2*a+k a c ∨ (3*a≤z ∧ z<3*a+k a c) := by
  have := s.width; have := s.offset; have := u.hi; have := u.lt;have := u.below
  by_cases j : 3*a≤z
  · have := u.fourth _ j p; unfold k; omega
  by_cases v : 2*a≤z
  · have := (u.right _ v (by omega)).mp p; unfold k; omega
  omega

theorem Panel.ct (s : Size a c) (u : Panel a c l w t P) : T a P a%2=0 := by
  have := s.width; have := s.offset; have := u.hi; have := u.lt; have := u.lo; have := u.odd
  have v : pop P (2*a) (2*a+t)+1=2*a+t-2*a :=
    cutCount (x:=2*a+l) (by omega) (by omega)
      (fun i b h => (u.right _ b (by omega)).trans (and_iff_right h))
  unfold T; rw [Gap.add _ (j:=2*a+t) (by omega) (by omega),
    pop0 (l:=2*a+t) (by intro i b h p; have := (u.right _ (by omega) (by omega)).mp p; omega)]
  omega

theorem Panel.ready (s : Size a c) (u : Panel a c l w t P) (g : 0<l) :
    P (2*a) ∧ P (2*a-1) ∧ P (2*a-2) ∧ U a P (c-2)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := u.lo
  refine ⟨(u.right _ (by omega) (by omega)).mpr (by omega),
    u.full _ (by unfold k; omega) (by omega),u.full _ (by unfold k; omega) (by omega),?_⟩
  unfold U
  rw [popfull (by intro i b h; rw [←Nat.add_sub_of_le b]; exact u.low _ (by omega))]
  omega

theorem Panel.parity (s : Size a c) (u : Panel a c l w t P)
    (r : i<c-2) : T a P i + (if l<i then 1 else 0)=i := by
  have := s.width; have := s.offset; have := u.lo
  unfold T
  split
  · have v : pop P (2*a) (2*a+i)+1=2*a+i-2*a :=
      cutCount (x:=2*a+l) (by omega) (by omega)
        (by intro z b h; rw [u.right z b (by omega)]; omega)
    omega
  rw [popfull (by intro z b h; rw [u.right z b (by omega)]; omega)]
  omega


def Alone (a w : Nat) (P : Board) := ∀ z, P z → z≤3*a+w
def More (a c l w : Nat) (M : Mark) (P : Board) := ∃ t, Panel a c l w t P ∧ M P
#print axioms Panel.ready
end
end NearPass.Hinge
