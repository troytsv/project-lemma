import Wide
import Narrow

namespace Interval
open JournalSix
variable {a c i : Nat}

theorem oddFail (r : Region a c) (oa : a%2=1) (oc : c%2=1)
    (hi : c+i≤a) (oi : i%2=1) : ¬ opening a c (a+i) := by
  rintro ⟨_,_,w⟩
  rw [del r] at w
  apply exclusive w
  change Wins _ _ .A (first a c i)
  have pos := r.1
  by_cases big : c≤i
  · obtain ⟨legal,sol⟩ := wide r oa oc hi oi big
    refine .choose (2*a) legal (by omega) ?_
    rwa [del r]
  · obtain ⟨legal,sol⟩ := narrow r oa oc hi oi (by omega)
    refine .choose (3*a) legal (by omega) ?_
    rwa [del r]

theorem bothOdd (r : Region a c) (oa : a%2=1) (oc : c%2=1) (x : Nat) :
    opening a c x ↔ a≤x ∧ x+c≤2*a ∧ x%2=1 := by
  have d := r
  unfold Region at d
  constructor
  · intro w
    have sx := (member r x).mp w.1
    have nz := w.2.1
    by_cases hi : 2*a≤x
    · exfalso
      by_cases h : x+c≤3*a ∨ 3*a≤x
      · have e : opening a c a := evenWin (i:=0) r oa oc (by omega) rfl
        exact clash r e (by omega : a<x) (by unfold D; omega) w
      · have e := evenWin (i:=a-c) r oa oc (by omega) (by omega)
        exact clash r e (by omega : a+(a-c)<x) (by unfold D; omega) w
    refine ⟨by omega,by omega,?_⟩
    apply Classical.byContradiction
    intro h
    have u := oddFail (i:=x-a) r oa oc (by omega) (by omega)
    rw [show a+(x-a)=x by omega] at u
    exact u w
  · intro h
    have w := evenWin (i:=x-a) r oa oc (by omega) (by omega)
    rwa [show a+(x-a)=x by omega] at w

theorem oddLaw (r : Region a c) (oa : a%2=1) (oc : c%2=1) (x : Nat) :
    opening a c x ↔ forecast a c x := by
  rw [bothOdd r oa oc]
  unfold forecast
  omega

end Interval

