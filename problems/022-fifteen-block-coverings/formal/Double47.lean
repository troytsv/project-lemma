import Scalar47

namespace Stars15.Wide

private theorem three_no_one {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (dn : 0 ≤ δ)
    (A : Scalar47 δ a X i) (B : Scalar47 δ b Y j) (C : Scalar47 δ c Z k)
    (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 15-20*δ) (cnt : i+j+k+l+m = 3) :
    i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1 ∧ l ≠ 1 ∧ m ≠ 1 := by
  have r : (i:ℝ)+j+k+l+m = 3 := by exact_mod_cast cnt
  have base {w f : ℝ} {n : ℕ} (q : Scalar47 δ w f n) :
      (n:ℝ)*(39/8) ≤ n*w := mul_le_mul_of_nonneg_left q.floor (Nat.cast_nonneg _)
  have more {w f : ℝ} {n : ℕ} (q : Scalar47 δ w f n) (one : n = 1) :
      (n:ℝ)*(39/8)+1 ≤ n*w := by
    have u := q.once one.le
    rw [one]
    norm_num
    linarith only [u]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · linarith only [price,dn,r,more A h,base B,base C,base D,base E]
  · linarith only [price,dn,r,base A,more B h,base C,base D,base E]
  · linarith only [price,dn,r,base A,base B,more C h,base D,base E]
  · linarith only [price,dn,r,base A,base B,base C,more D h,base E]
  · linarith only [price,dn,r,base A,base B,base C,base D,more E h]

/-- A single contact off the repeated pair cannot supply the missing cost. -/
private theorem remote_cost {δ c d e Z U V : ℝ} {k l m : ℕ} (dn : 0 ≤ δ)
    (C : Scalar47 δ c Z k) (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (re : 4*e+V = 153/4-δ) (one : k+l+m = 1) :
    (Z+U)/5+V/4 ≤ 91/150 := by
  have unit {w f : ℝ} {n : ℕ} (q : Scalar47 δ w f n) (h : n = 1) :
      f ≤ 5-(w+δ)/3 := by simpa only [h,Nat.cast_one,one_mul] using q.top
  rcases (show k = 1 ∨ l = 1 ∨ m = 1 by omega) with h | h | h
  · linarith only [unit C h,C.once h.le,D.zero (by omega),E.zero (by omega),dn]
  · linarith only [unit D h,D.once h.le,C.zero (by omega),E.zero (by omega),dn]
  · linarith only [unit E h,re,D.zero (by omega),C.zero (by omega),dn]

set_option maxHeartbeats 800000 in
/-- Repeat multigraph ab twice, cd once. No geometric assumption about the
    triple sites enters here. The count bound forces a tight triple separately. -/
theorem double47 {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (dn : 0 ≤ δ) (du : δ < 3/8)
    (A : Scalar47 δ a X i) (B : Scalar47 δ b Y j) (C : Scalar47 δ c Z k)
    (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (mass : a+b+c+d+e = 147/4-4*δ)
    (count : i+j+k+l+m ≤ 3)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 15-20*δ)
    (ra : 4*a+2*b+X = 153/4-δ) (rb : 4*b+2*a+Y = 153/4-δ)
    (rc : 4*c+d+Z = 153/4-δ) (rd : 4*d+c+U = 153/4-δ)
    (re : 4*e+V = 153/4-δ) :
    i+j+k+l+m < 3 ∧ ¬Hits47 a b c d e := by
  have noone := three_no_one dn A B C D E price
  have pos : 1 ≤ i+j := by
    by_contra! bad
    linarith only [A.clean (by omega),B.clean (by omega),A.nn,ra,dn]
  have away : k+l+m = 0 := by
    by_contra bad
    have two : i+j+k+l+m = 2 := by
      by_contra ne
      obtain ⟨x,y,z,u,v⟩ := noone (by omega)
      omega
    have left : i+j = 1 := by omega
    have pair : X+Y ≤ 57/40 := by
      rcases (show i = 0 ∨ j = 0 by omega) with x|y
      · linarith only [ra,rb,A.zero x,B.once (by omega),dn]
      · linarith only [ra,rb,B.zero y,A.once (by omega),dn]
    have rest := remote_cost dn C D E re (by omega)
    have cost : (X+Y)/6+(Z+U)/5+V/4 = 69/80+181*δ/60 := by
      linarith only [ra,rb,rc,rd,re,mass]
    linarith only [cost,pair,rest,dn]
  have cz := C.zero (by omega)
  have dz := D.zero (by omega)
  have ez := E.zero (by omega)
  have ab : a+b = 951/80-67*δ/20 := by linarith only [mass,rc,rd,re,cz,dz,ez]
  have ai : i ≠ 0 := by
    intro h
    linarith only [ab,ra,A.zero h,B.floor,dn]
  have bj : j ≠ 0 := by
    intro h
    linarith only [ab,rb,B.zero h,A.floor,dn]
  have few : i+j+k+l+m < 3 := by
    by_contra! large
    obtain ⟨x,y,_⟩ := noone (by omega)
    omega
  refine ⟨few,?_⟩
  have ha : a ≤ 479/80 := by linarith only [ab,B.once (by omega),dn]
  have hb : b ≤ 479/80 := by linarith only [ab,A.once (by omega),dn]
  have hc : c ≤ 153/20 := by linarith only [rc,rd,cz,dz,dn]
  have hd : d ≤ 153/20 := by linarith only [rc,rd,cz,dz,dn]
  have he : e ≤ 153/16 := by linarith only [re,ez,dn]
  have big : 93/4 < c+d+e := by linarith only [rc,rd,re,cz,dz,ez,du]
  unfold Hits47
  rintro (h|h|h|h|h|h|h|h|h|h) <;> linarith only [ha,hb,hc,hd,he,big,h]

#print axioms double47
end Stars15.Wide
