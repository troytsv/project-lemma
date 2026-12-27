import CoastPassSecond
import CrestPassA
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


def moveZ (a : Nat) (W : Board) := fun t=>5*a≤t ∧ W (t-5*a)

theorem merge (a c x y : Nat) (Q W : Board) :
    back a c x y (fun t=>Q t ∨ W t)=
      DuoPass.augment (back a c x y Q) (moveZ a W) := by
  funext z;apply propext
  unfold back DuoPass.augment moveZ;rw [and_or_left,or_assoc]

theorem moveSupport (a : Nat) (w : DuoPass.inside (k+2) x W) :
    DuoPass.inside (5*a+(k+2)) (5*a+x) (moveZ a W) := by
  rintro t ⟨l,p⟩
  have :=w _ p;omega

theorem moveCount (a : Nat) (W : Board) :
    pop (moveZ a W) (5*a+(k+2)) (5*a+x)=pop W (k+2) x :=
  DuoPass.popShift _ _ _ (by intro i _ _;unfold moveZ;simp)

theorem fixedWings (s : Bounds a c k n) (g : Wing.Checks a c k n) : Wings a c k n := by
  constructor
  · intro x l u W w e
    rw [merge]
    exact Wing.standard s (Wing.light s l) (g.front x l u) (Wing.lightRule s l u)
      (by omega) (moveSupport a w) (by rw [moveCount];exact e)
  intro x l u W w e
  rw [merge]
  exact Wing.odd s g l u (moveSupport a w) (by rw [moveCount];exact e)

/-- Only fixed positions and single-index choices remain. -/
structure Checks (a c k n : Nat) : Prop where
  gaps : Gaps a c k n
  simple : Simple a c k n
  first : First a c k n
  nil : none a c k n
  wings : Wing.Checks a c k n

theorem Checks.toReturns (s : Bounds a c k n) (g : Checks a c k n) : Returns a c k n :=
  ⟨g.gaps,g.simple,g.first,g.nil,fixedWings s g.wings⟩

theorem checks (s : Params a c r n) (l : 10≤n) (w : 3*n≤r)
    (g : Checks a c (a-c) n) (m : DuoPass.Rows a c n) : Tests a c r n := by
  have b:=bounds s l w
  exact link s l w (g.toReturns b) m (fun f=>CrestPass.shortA b.toSize b.e l b.w f)

theorem through (s : Bounds a c k n) (h : earlier a c n P) (g : Gaps a c k n)
    (b : x≤4*a) : ¬goodAt a c off P x := by
  by_cases z : x=4*a
  · subst x
    exact (capA s h (fun f=>CrestPass.shortA s.toSize s.e s.l s.w f)).reject
  exact excludeQ s h g (by omega)

#print axioms fixedWings
#print axioms through
#print axioms checks
end
end Screen.Coast
