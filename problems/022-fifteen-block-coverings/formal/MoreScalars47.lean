import Scalar47

namespace Stars15.Wide

/-- With at least two contacts, an index charged once forces exactly two
    contacts overall. Both then cost at least 59/10. -/
private theorem split_cost47 {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (range : 0 ≤ δ ∧ δ < 3/8)
    (A : Scalar47 δ a X i) (B : Scalar47 δ b Y j) (C : Scalar47 δ c Z k)
    (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (count : i+j+k+l+m ≤ 3)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 15-20*δ)
    (one : i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1 ∨ m = 1)
    (two : 2 ≤ i+j+k+l+m) : i+j+k+l+m = 2 ∧ δ ≤ 4/25 := by
  have dn := range.1
  have base {w f : ℝ} {n : ℕ} (q : Scalar47 δ w f n) :
      (n:ℝ)*(39/8) ≤ n*w := mul_le_mul_of_nonneg_left q.floor (Nat.cast_nonneg _)
  have more {w f : ℝ} {n : ℕ} (q : Scalar47 δ w f n) (h : n = 1) :
      (n:ℝ)*(39/8)+1 ≤ n*w := by
    have lo := q.once h.le
    rw [h]
    norm_num
    linarith only [lo]
  have eq : i+j+k+l+m = 2 := by
    by_contra h
    have r : (i:ℝ)+j+k+l+m = 3 := by exact_mod_cast (show i+j+k+l+m = 3 by omega)
    rcases one with t|t|t|t|t
    · linarith only [price,dn,r,more A t,base B,base C,base D,base E]
    · linarith only [price,dn,r,base A,more B t,base C,base D,base E]
    · linarith only [price,dn,r,base A,base B,more C t,base D,base E]
    · linarith only [price,dn,r,base A,base B,base C,more D t,base E]
    · linarith only [price,dn,r,base A,base B,base C,base D,more E t]
  have rate {w f : ℝ} {n : ℕ} (q : Scalar47 δ w f n) (h : n ≤ 1) :
      (n:ℝ)*(59/10) ≤ n*w := mul_le_mul_of_nonneg_left (q.once h) (Nat.cast_nonneg _)
  have r : (i:ℝ)+j+k+l+m = 2 := by exact_mod_cast eq
  refine ⟨eq,?_⟩
  linarith only [price,r,rate A (by omega),rate B (by omega),rate C (by omega),
    rate D (by omega),rate E (by omega)]

set_option maxHeartbeats 600000 in
/-- The triangle needs at least two contacts. Neither isolated row can
    then be charged, which leaves too little mass on the triangle. -/
theorem triangle47 {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (dn : 0 ≤ δ) (du : δ < 3/8)
    (A : Scalar47 δ a X i) (B : Scalar47 δ b Y j) (C : Scalar47 δ c Z k)
    (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (mass : a+b+c+d+e = 147/4-4*δ)
    (count : i+j+k+l+m ≤ 3)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 15-20*δ)
    (ra : 4*a+b+c+X = 153/4-δ) (rb : 4*b+a+c+Y = 153/4-δ)
    (rc : 4*c+a+b+Z = 153/4-δ) (rd : 4*d+U = 153/4-δ)
    (re : 4*e+V = 153/4-δ) : False := by
  -- The triangle only needs nonnegativity.
  have need : 2 ≤ i+j+k := by
    by_contra! h
    rcases (show (i = 0 ∧ j = 0) ∨ (i = 0 ∧ k = 0) ∨ (j = 0 ∧ k = 0) by omega) with
      ⟨x,y⟩|⟨x,z⟩|⟨y,z⟩
    · linarith only [ra,A.nn,dn,A.clean x,B.clean y,C.once (by omega)]
    · linarith only [rc,C.nn,dn,A.clean x,C.clean z,B.once (by omega)]
    · linarith only [rb,B.nn,dn,B.clean y,C.clean z,A.once (by omega)]
  have three : i+j+k+l+m = 3 → i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1 ∧ l ≠ 1 ∧ m ≠ 1 := by
    intro h
    by_cases one : i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1 ∨ m = 1
    · have eq := (split_cost47 ⟨dn,du⟩ A B C D E count price one (by omega)).1
      omega
    · omega
  have clean : l = 0 ∧ m = 0 := by
    by_contra h
    have := three (by omega)
    omega
  have sum : a+b+c ≤ 141/8 := by
    linarith only [dn,mass,rd,re,D.zero clean.1,E.zero clean.2]
  have shape : (i ≤ 1 ∧ j ≤ 1 ∧ k ≤ 1) ∨ (i = 0 ∧ j = 0) ∨
      (i = 0 ∧ k = 0) ∨ (j = 0 ∧ k = 0) := by
    by_cases h : i+j+k+l+m = 3
    · have := three h
      omega
    · omega
  rcases shape with ⟨x,y,z⟩|⟨x,y⟩|⟨x,z⟩|⟨y,z⟩
  · linarith only [sum,A.once x,B.once y,C.once z]
  · linarith only [sum,A.clean x,B.clean y,C.floor]
  · linarith only [sum,A.clean x,B.floor,C.clean z]
  · linarith only [sum,A.floor,B.clean y,C.clean z]

set_option maxHeartbeats 600000 in
/-- On the path c-a-b-d each outer edge requires a charged end. A clean
    internal vertex would make the total mass too small. -/
theorem path47 {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (dn : 0 ≤ δ) (du : δ < 3/8)
    (A : Scalar47 δ a X i) (B : Scalar47 δ b Y j) (C : Scalar47 δ c Z k)
    (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (mass : a+b+c+d+e = 147/4-4*δ)
    (count : i+j+k+l+m ≤ 3)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 15-20*δ)
    (ra : 4*a+b+c+X = 153/4-δ) (rb : 4*b+a+d+Y = 153/4-δ)
    (rc : 4*c+a+Z = 153/4-δ) (rd : 4*d+b+U = 153/4-δ)
    (re : 4*e+V = 153/4-δ) : False := by
  -- Split charges will give the stronger bound δ ≤ 4/25.
  have left : 1 ≤ i+k := by
    by_contra! h
    linarith only [ra,rc,dn,A.nn,A.clean (by omega),B.floor,C.zero (by omega)]
  have right : 1 ≤ j+l := by
    by_contra! h
    linarith only [rb,rd,dn,B.nn,B.clean (by omega),A.floor,D.zero (by omega)]
  obtain ⟨eq,small⟩ := split_cost47 ⟨dn,du⟩ A B C D E count price (by omega) (by omega)
  have ai : i ≠ 0 := by
    intro h
    linarith only [mass,small,ra,rd,re,A.nn,D.nn,E.nn,A.clean h,B.once (by omega)]
  have bj : j ≠ 0 := by
    intro h
    linarith only [mass,small,rb,rc,re,B.nn,C.nn,E.nn,B.clean h,A.once (by omega)]
  linarith only [mass,dn,rc,rd,re,C.zero (by omega),D.zero (by omega),E.zero (by omega),
    A.once (by omega),B.once (by omega)]

set_option maxHeartbeats 600000 in
/-- A two-edge fork and a disjoint edge. The center is too light for
    a split charge and still lighter if all other rows are clean. -/
theorem fork47 {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (dn : 0 ≤ δ) (du : δ < 3/8)
    (A : Scalar47 δ a X i) (B : Scalar47 δ b Y j) (C : Scalar47 δ c Z k)
    (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (mass : a+b+c+d+e = 147/4-4*δ)
    (count : i+j+k+l+m ≤ 3)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 15-20*δ)
    (ra : 4*a+b+c+X = 153/4-δ) (rb : 4*b+a+Y = 153/4-δ)
    (rc : 4*c+a+Z = 153/4-δ) (rd : 4*d+e+U = 153/4-δ)
    (re : 4*e+d+V = 153/4-δ) : False := by
  have upper : a ≤ 28/5+13*δ/15 := by
    linarith only [mass,ra,rd,re,A.nn,D.nn,E.nn]
  have ai : i ≠ 0 := by
    intro h
    linarith only [A.clean h,du,upper]
  have rest : j+k+l+m = 0 := by
    by_contra h
    obtain ⟨eq,small⟩ := split_cost47 ⟨dn,du⟩ A B C D E count price (by omega) (by omega)
    linarith only [upper,small,A.once (by omega)]
  linarith only [mass,dn,rb,rc,rd,re,B.zero (by omega),C.zero (by omega),D.zero (by omega),
    E.zero (by omega),A.floor]

#print axioms triangle47
#print axioms path47
#print axioms fork47

end Stars15.Wide
