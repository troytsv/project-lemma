import Silence

namespace Clearance
open Interval

variable {a c m x y i : Nat}

theorem limits (mc : c=m+1) (lo : 10≤m) (r : 2*m≤a-m) :
    Region a c ∧ a-m≥m+6 ∧ m+2<a-m-1 ∧ a-m+4-m≥m+4 ∧
      a+m≤2*(a-m) ∧ m≤a-m-m := by
  unfold Region
  omega

/-- Strict cross-row comparisons. Q is based at 3a, A at 4a, B at 5a.
    A_a, also known as B_0, is included. -/
theorem rows (mc : c=m+1) (r : 2*m≤a-m)
    (px : 0<x) (hx : x≤a) (py : 0<y) (hy : y≤a) :
    (D a c (3*a+x) (4*a+y) ↔ x≤y ∧ y<x+(a-m)) ∧
    (D a c (4*a+x) (5*a+y) ↔ x≤y ∧ y<x+(a-m)) ∧
    (D a c (3*a+x) (5*a+y) ↔ y+m<x ∨ x≤y) := by
  unfold D
  omega

theorem wall (mc : c=m+1) (lo : 10≤m) (r : 2*m≤a-m)
    (hy : m≤y) (upper : y<a+m) :
    D a c (4*a+m) (5*a+y) ∨ D a c (4*a+(a-m)) (5*a+y) := by
  unfold D
  omega

theorem overlap (mc : c=m+1) (lo : 10≤m) (r : 2*m≤a-m)
    (px : 0<x) (hx : x≤m) (hy : y≤a) :
    (D a c (3*a+x) (4*a+y) ∨ D a c (3*a+m+x) (4*a+y) ↔ x≤y) ∧
    (D a c (3*a+x) (5*a+y) ∨ D a c (3*a+m+x) (5*a+y)) := by
  unfold D
  omega

theorem right (mc : c=m+1) (lo : 10≤m) (r : 2*m≤a-m)
    (px : a-m+2≤x) (hx : x≤a-2) (hi : i≤m-2) (hy : y≤a) :
    (y<i → D a c (3*a+x) (5*a+y)) ∧
    (D a c (3*a+x) (4*a+y) ∨ D a c (3*a+m+1) (4*a+y) ↔ m<y) := by
  unfold D
  omega

theorem endpoint :
    ¬D 28 11 (4*28+10) (5*28+36) ∧ ¬D 28 11 (4*28+18) (5*28+36) := by
  unfold D
  omega

#print axioms limits
#print axioms rows
#print axioms wall
#print axioms overlap
#print axioms right
#print axioms endpoint
end Clearance
