import DuoPassYJoin
import DuoPassTipDone
import FanFifthEndLaw
import DuoPassRead
namespace Screen.DuoPass
open Interval Layers Screen.Coast
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

theorem fifthBound (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) : Fifth a c m :=
  let sz:=bounds s h w
  Y.together s h w (Y.Jump.p2Bound sz) (EdgeFifth.lastQ s h w) (FifthHigh.complete s h w)
    (FanFifth.splitDone sz) (FanFifth.completed sz)

structure Rig (a c m : Nat) : Prop where
  ends : ∀ j, j=m-1 ∨ j=m-2 →
    Lower a c m (upon a c (endShape a m j)) (endMove a m j)
  inner : ∀ j, 4≤j → j≤m-2 →
    Lower a c m (upon a c (middle a m j)) (midMove a m j)
  first : ∀ i j, Screen.slot m i → 4≤i → 6*a+i-m≤j → j<6*a-1 →
    Loss a c off (board a c i (j+1-5*a) 0 i (atPt j) nil)
  last : ∀ i, Screen.slot m i → 4≤i → Loss a c off (board a c i 2 0 2 (atPt (6*a-1)) nil)

theorem exterior (s : Params a c r m) (h : 10≤m) (w : 3*m≤r)
    (e : ∀ j, j=m-1 ∨ j=m-2 → Lower a c m (upon a c (endShape a m j)) (endMove a m j))
    (q : ∀ j, 4≤j → j≤m-2 → Lower a c m (upon a c (middle a m j)) (midMove a m j)) :
    Two a c m where
  even _ v d := (fifthBound s h w).lift s h v d
  edge j b := edge s h b (e j b) q

theorem row (s : Params a c r m) (h : 10≤m) (w : 3*m≤r)
    (f : ∀ i j, Screen.slot m i → 4≤i → 6*a+i-m≤j → j<6*a-1 →
       Loss a c off (board a c i (j+1-5*a) 0 i (atPt j) nil))
    (g : ∀ i, Screen.slot m i → 4≤i → Loss a c off (board a c i 2 0 2 (atPt (6*a-1)) nil)) :
    Next a c m where
  empty _ v d := Opening.looseLaw s h w v d
  first := f
  one _ v u := one s v u (Opening.Tip.top (bounds s h w) u v.2.1)
  two := g

theorem rig (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) (g : Rig a c m) :
    (∀ Q, Loss a c off (cut a c (seed a c m Q) (4*a+2)) →
      strip r m Q%2=1 ∧ ¬((Q r ∨ Q (r+1)) ∧ Q (r+2) ∧ Q (r+3))) ∧
    (∀ Q i, Screen.slot m i → 4≤i → Loss a c off (cut a c (seed a c m Q) (4*a+i)) →
      ¬Q r ∧ Q (r+1) ∧ ¬Q (r+2) ∧ Q (r+3)) :=
  ⟨two s (by omega) (exterior s h w g.ends g.inner),next s (row s h w g.first g.last)⟩
#print axioms fifthBound
#print axioms exterior
#print axioms row
#print axioms rig
end
end Screen.DuoPass
