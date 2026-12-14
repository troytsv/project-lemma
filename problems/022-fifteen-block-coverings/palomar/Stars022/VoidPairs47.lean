module

public import Stars022.Double47
public import Stars022.Triple47

@[expose] public section

-- Simple47.lean
section
open Finset
namespace Stars15.Wide

/-- The first three scalar obstructions on the labelled physical rows
leave only three simple graphs of maximum degree two. -/
def Simple47 (a b c d e : Edge) : Prop :=
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 1 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 1 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 1)

theorem simple47 (z : Wide) (h : Core47 z) {a b c d e : Edge} (v : Five47 z a b c d e) :
    Simple47 a b c d e := by
  have lim := v.limited
  rcases v.cases with ⟨ab,ac,ad,ae,_⟩|⟨ab,ac,ad,ae,_⟩|r|⟨ab,ac,ad,ae,_⟩|r
  · simp [ab,ac,ad,ae] at lim
  · simp [ab,ac,ad,ae] at lim
  · obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
    have ra := v.ra
    have rb := v.rb
    have rc := v.rc
    have rd := v.rd
    have re := v.re
    norm_num [ab,ac,ad,ae,bc,bd,be,cd,ce,de] at ra rb rc rd re
    obtain ⟨small,avoid⟩ := double47 z.delta_nonneg h.delta v.sa v.sb v.sc v.sd v.se
      v.mass v.count v.price ra rb rc rd re
    exact (avoid (v.tight small)).elim
  · simp [ab,ac,ad,ae] at lim
  · exact r

end Stars15.Wide
end

-- MoreScalars47.lean
section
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


end Stars15.Wide
end

-- Exposed47.lean
section
open Finset
namespace Stars15.Wide

/-- Each simple graph fails the weight constraints when every quint
has a private site among the quints. -/
theorem exposed47 (z : Wide) (h : Core47 z) :
    ∃ s ∈ z.G, ∀ x ∈ s, deg z.G x ≠ 1 := by
  by_contra! all
  have single (q : Edge) (hq : q ∈ z.G) : ∃ x, star z.G x = {q} := by
    obtain ⟨x,hx,one⟩ := all q hq
    obtain ⟨p,eq⟩ := card_eq_one.mp one
    have qp : q ∈ star z.G x := mem_filter.mpr ⟨hq,hx⟩
    rw [eq,mem_singleton] at qp
    exact ⟨x,by rw [eq,qp]⟩
  obtain ⟨a,b,c,d,e,_,v⟩ := z.five47 h single
  have ra := v.ra
  have rb := v.rb
  have rc := v.rc
  have rd := v.rd
  have re := v.re
  rcases z.simple47 h v with r|r|r
  · obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
    norm_num [ab,ac,ad,ae,bc,bd,be,cd,ce,de,← add_assoc] at ra rb rc rd re
    exact triangle47 z.delta_nonneg h.delta v.sa v.sb v.sc v.sd v.se
      v.mass v.count v.price ra rb rc rd re
  · obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
    norm_num [ab,ac,ad,ae,bc,bd,be,cd,ce,de,← add_assoc] at ra rb rc rd re
    exact path47 z.delta_nonneg h.delta v.sa v.sb v.sc v.sd v.se
      v.mass v.count v.price ra rb rc rd re
  · obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
    norm_num [ab,ac,ad,ae,bc,bd,be,cd,ce,de,← add_assoc] at ra rb rc rd re
    exact fork47 z.delta_nonneg h.delta v.sa v.sb v.sc v.sd v.se
      v.mass v.count v.price ra rb rc rd re

end Stars15.Wide
end

-- VoidArith47.lean
section
namespace Stars15.Wide.VoidArith

/-- Quint weight, four-weighted cost and extra count. -/
structure Tip where
  w : ℝ
  f : ℝ
  e : ℕ

structure Limits (δ : ℝ) (v : Tip) : Prop where
  low : 63/16 - 15/4*δ ≤ v.w
  cap : 4*v.w ≤ 153/4 - δ
  nn : 0 ≤ v.f
  top : v.f ≤ (v.e:ℝ)*(5-(v.w+δ)/3)
  count : v.e ≤ 3
  price : (v.e:ℝ)*v.w ≤ 15-20*δ

/-- Repeats consist of cd and two contacts from s to a,b,c,d with
    multiplicities i,j,k,l. The two endpoints need not be distinct. -/
structure Model (δ : ℝ) (s a b c d : Tip) (i j k l : ℕ) : Prop where
  dn : 0 ≤ δ
  du : δ < 3/8
  hs : Limits δ s
  ha : Limits δ a
  hb : Limits δ b
  hc : Limits δ c
  hd : Limits δ d
  size : i+j+k+l = 2
  total : s.w+a.w+b.w+c.w+d.w = 147/4-4*δ
  count : s.e+a.e+b.e+c.e+d.e ≤ 3
  price : (s.e:ℝ)*s.w + (a.e:ℝ)*a.w + (b.e:ℝ)*b.w + (c.e:ℝ)*c.w +
    (d.e:ℝ)*d.w ≤ 15-20*δ
  rs : 4*s.w+i*a.w+j*b.w+k*c.w+l*d.w+s.f = 153/4-δ
  ra : 4*a.w+i*s.w+a.f = 153/4-δ
  rb : 4*b.w+j*s.w+b.f = 153/4-δ
  rc : 4*c.w+k*s.w+d.w+c.f = 153/4-δ
  rd : 4*d.w+l*s.w+c.w+d.f = 153/4-δ
  x : s.w+a.w+b.w ≤ 93/4
  y : a.w+c.w+d.w ≤ 93/4
  u : b.w+c.w+d.w ≤ 93/4
  force : s.e+a.e+b.e+c.e+d.e ≤ 2 →
    a.w+c.w+d.w = 93/4 ∧ b.w+c.w+d.w = 93/4
  cutC : k = 0 → c.e = 0 → 33/4 ≤ c.w ∨ 53/4 ≤ s.w+c.w
  cutD : l = 0 → d.e = 0 → 33/4 ≤ d.w ∨ 53/4 ≤ s.w+d.w

variable {δ : ℝ} {s a b c d u : Tip} {i j k l : ℕ}
theorem Limits.clean (v : Limits δ u) (e : u.e = 0) : u.f = 0 := by
  have top := v.top
  simp only [e,Nat.cast_zero,zero_mul] at top
  exact le_antisymm top v.nn

theorem Limits.positive (v : Limits δ u) (du : δ < 3/8) : 0 ≤ u.w := by
  linarith only [du,v.low]

theorem Limits.no_charge (v : Limits δ u) (du : δ < 3/8) :
    0 ≤ (u.e:ℝ)*u.w := mul_nonneg (Nat.cast_nonneg _) (v.positive du)

theorem Limits.charge (v : Limits δ u) (du : δ < 3/8) (n : ℕ) (atLeast : n ≤ u.e) :
    (n:ℝ)*u.w ≤ (u.e:ℝ)*u.w :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr atLeast) (v.positive du)

theorem Limits.at_most (v : Limits δ u) (du : δ < 3/8) (n : ℕ) (few : u.e ≤ n) :
    u.f ≤ (n:ℝ)*(5-(u.w+δ)/3) :=
  v.top.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (by linarith only [du,v.cap]))

theorem Limits.isolated (v : Limits δ u) (dn : 0 ≤ δ) (du : δ < 3/8)
    (row : 4*u.w+u.f = 153/4-δ) : 9 ≤ u.w := by
  have first := v.at_most du 3 v.count
  norm_num at first
  have few : u.e ≤ 1 := by
    by_contra! n
    have paid := v.charge du 2 n
    norm_num at paid
    linarith only [row,first,v.price,paid,dn]
  have second := v.at_most du 1 few
  norm_num at second
  linarith only [row,second,du]

theorem one_step (n : ℕ) (x : ℝ) (pos : 0 ≤ x) (nz : 0 < n) : x ≤ n*x :=
  le_mul_of_one_le_left pos (Nat.one_le_cast.mpr nz)

theorem from_repeat (m : Model δ s a b c d i j k l) (seen : 0 < i+j) :
    21/4-5*δ ≤ s.w ∧ s.e+a.e+b.e+c.e+d.e ≤ 2 := by
  let B := 21/4-5*δ
  have sa : 4*s.w+i*a.w ≤ 153/4-δ := by
    linarith only [m.rs,m.hs.nn,
      mul_nonneg (Nat.cast_nonneg j) (m.hb.positive m.du),
      mul_nonneg (Nat.cast_nonneg k) (m.hc.positive m.du),
      mul_nonneg (Nat.cast_nonneg l) (m.hd.positive m.du)]
  have sb : 4*s.w+j*b.w ≤ 153/4-δ := by
    linarith only [m.rs,m.hs.nn,
      mul_nonneg (Nat.cast_nonneg i) (m.ha.positive m.du),
      mul_nonneg (Nat.cast_nonneg k) (m.hc.positive m.du),
      mul_nonneg (Nat.cast_nonneg l) (m.hd.positive m.du)]
  have bs : B ≤ s.w := by
    unfold B
    rcases (show 0 < i ∨ 0 < j by omega) with h|h
    · linarith only [m.total,m.u,m.ra,m.ha.nn,one_step i s.w (m.hs.positive m.du) h]
    · linarith only [m.total,m.y,m.rb,m.hb.nn,one_step j s.w (m.hs.positive m.du) h]
  have ba : B ≤ a.w := by
    unfold B
    by_cases h : i = 0
    · have eq := m.ra
      simp [h] at eq
      linarith only [m.ha.isolated m.dn m.du eq,m.dn]
    linarith only [m.total,m.u,sa,one_step i a.w (m.ha.positive m.du) (Nat.pos_of_ne_zero h)]
  have bb : B ≤ b.w := by
    unfold B
    by_cases h : j = 0
    · have eq := m.rb
      simp [h] at eq
      linarith only [m.hb.isolated m.dn m.du eq,m.dn]
    linarith only [m.total,m.y,sb,one_step j b.w (m.hb.positive m.du) (Nat.pos_of_ne_zero h)]
  have bc : B ≤ c.w := by
    unfold B
    linarith only [m.total,m.x,m.rd,m.hd.nn,mul_nonneg (Nat.cast_nonneg l) (m.hs.positive m.du)]
  have bd : B ≤ d.w := by
    unfold B
    linarith only [m.total,m.x,m.rc,m.hc.nn,mul_nonneg (Nat.cast_nonneg k) (m.hs.positive m.du)]
  refine ⟨bs,?_⟩
  by_contra! many
  have three : (3:ℝ) ≤ s.e + a.e + b.e + c.e + (d.e:ℝ) := by
    exact_mod_cast (show 3 ≤ s.e+a.e+b.e+c.e+d.e by omega)
  have pos : 0 ≤ B := by unfold B; linarith only [m.du]
  have floor : 3*B ≤ 15-20*δ := by
    linarith only [mul_le_mul_of_nonneg_right three pos,m.price,
      mul_le_mul_of_nonneg_left bs (Nat.cast_nonneg s.e),
      mul_le_mul_of_nonneg_left ba (Nat.cast_nonneg a.e),
      mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg b.e),
      mul_le_mul_of_nonneg_left bc (Nat.cast_nonneg c.e),
      mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg d.e)]
  unfold B at floor
  linarith only [floor,m.dn]

end Stars15.Wide.VoidArith
end

-- VoidEnd47.lean
section
namespace Stars15.Wide.VoidArith
variable {δ : ℝ} {s a b c d : Tip} {i j k l : ℕ}

/-- A repeat touching a or b forces both side triples tight. Their
common weight equation removes all but the two different endpoints. -/
private theorem crossed (m : Model δ s a b c d i j k l) (hit : 0 < i+j) : False := by
  obtain ⟨floor,few⟩ := from_repeat m hit
  obtain ⟨ca,cb⟩ := m.force few
  have eq : a.w = b.w := by linarith only [ca,cb]
  have non := m.hs.positive m.du
  have ia : i ≠ 0 := by
    intro no
    have row := m.ra
    simp [no] at row
    linarith only [eq,floor,m.ha.isolated m.dn m.du row,
      m.rb,one_step j s.w non (by omega),m.hb.nn,m.du]
  have jb : j ≠ 0 := by
    intro no
    have row := m.rb
    simp [no] at row
    linarith only [eq,floor,m.hb.isolated m.dn m.du row,
      m.ra,one_step i s.w non (by omega),m.ha.nn,m.du]
  have cards := m.size
  obtain ⟨i1,j1,k0,l0⟩ : i=1 ∧ j=1 ∧ k=0 ∧ l=0 := by omega
  have rs := m.rs
  have ra := m.ra
  have rb := m.rb
  have rc := m.rc
  have rd := m.rd
  norm_num [i1,j1,k0,l0] at rs ra rb rc rd
  have cost0 : a.f = 0 := by
    by_contra nz
    have ae : 1 ≤ a.e := Nat.pos_of_ne_zero (fun e => nz (m.ha.clean e))
    have be : 1 ≤ b.e := Nat.pos_of_ne_zero (fun e => nz (by
      linarith only [eq,ra,rb,m.hb.clean e]))
    have chargeA := m.ha.charge m.du 1 ae
    have chargeB := m.hb.charge m.du 1 be
    norm_num at chargeA chargeB
    linarith only [ca,cb,rc,rd,m.hc.nn,m.hd.nn,m.price,chargeA,chargeB,
      m.hs.no_charge m.du,m.hc.no_charge m.du,m.hd.no_charge m.du,m.dn]
  have aw : a.w = 33/4+δ := by linarith only [m.total,ra,cb,cost0]
  have sw : s.w = 21/4-5*δ := by linarith only [aw,ra,cost0]
  have billed : s.e ≠ 0 := by
    intro free
    linarith only [rs,eq,aw,sw,m.dn,m.hs.clean free]
  rcases (show c.e = 0 ∨ d.e = 0 by omega) with clean|clean
  · rcases m.cutC k0 clean with cut|cut <;>
      linarith only [rc,m.hc.clean clean,ca,aw,sw,cut,m.dn]
  · rcases m.cutD l0 clean with cut|cut <;>
      linarith only [rd,m.hd.clean clean,ca,aw,sw,cut,m.dn]

/-- When both contacts hit c or d, the two isolated weights are large.
Even putting both contacts on one endpoint cannot cost more than c+d. -/
private theorem uncrossed (m : Model δ s a b c d i j k l) (no : i+j = 0) : False := by
  have cards := m.size
  have rs := m.rs
  have ra := m.ra
  have rb := m.rb
  have rc := m.rc
  have rd := m.rd
  have zi : i=0 := by omega
  have zj : j=0 := by omega
  norm_num [zi,zj] at rs ra rb
  have a9 := m.ha.isolated m.dn m.du ra
  have b9 := m.hb.isolated m.dn m.du rb
  have upper : (k:ℝ)*c.w + (l:ℝ)*d.w ≤ c.w+d.w := by
    rcases (show k=2 ∧ l=0 ∨ k=1 ∧ l=1 ∨ k=0 ∧ l=2 by omega) with
      ⟨k2,l0⟩|⟨k1,l1⟩|⟨k0,l2⟩
    · norm_num [k2,l0] at rc ⊢
      linarith only [m.du,m.total,m.x,a9,b9,m.ha.cap,m.hb.cap,rc,m.hc.nn]
    · norm_num [k1,l1]
    · norm_num [k0,l2] at rd ⊢
      linarith only [m.du,m.total,m.x,a9,b9,m.ha.cap,m.hb.cap,rd,m.hd.nn]
  have two : 2 ≤ s.e := by
    by_contra! few
    have cost := m.hs.at_most m.du 1 (by omega)
    norm_num at cost
    linarith only [rs,upper,m.total,m.x,a9,b9,m.dn,cost,m.hs.low]
  have charge := m.hs.charge m.du 2 two
  norm_num at charge
  have ae : a.e = 0 := by
    by_contra ne
    have ax := m.ha.charge m.du 1 (Nat.pos_of_ne_zero ne)
    norm_num at ax
    linarith only [m.price,charge,m.hs.low,ax,a9,m.dn,m.hb.no_charge m.du,
      m.hc.no_charge m.du,m.hd.no_charge m.du]
  have be : b.e = 0 := by
    by_contra ne
    have bx := m.hb.charge m.du 1 (Nat.pos_of_ne_zero ne)
    norm_num at bx
    linarith only [m.price,charge,m.hs.low,bx,b9,m.dn,m.ha.no_charge m.du,
      m.hc.no_charge m.du,m.hd.no_charge m.du]
  have three : 3 ≤ s.e := by
    by_contra! few
    have cost := m.hs.at_most m.du 2 (by omega)
    norm_num at cost
    linarith only [rs,upper,m.total,m.x,ra,rb,m.ha.clean ae,m.hb.clean be,m.du,cost,m.hs.low]
  have n := m.count
  have ce := m.hc.clean (by omega)
  have de := m.hd.clean (by omega)
  have adds : (k:ℝ)*s.w+(l:ℝ)*s.w=2*s.w := by
    rw [← add_mul,← Nat.cast_add,show k+l=2 by omega]
    norm_num
  linarith only [rc,rd,ce,de,adds,m.total,ra,rb,m.ha.clean ae,m.hb.clean be,m.dn,m.hs.low]

theorem impossible (m : Model δ s a b c d i j k l) : False := by
  rcases Nat.eq_zero_or_pos (i+j) with a|a
  · exact uncrossed m a
  · exact crossed m a

end Stars15.Wide.VoidArith
end

-- VoidGeo47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide)

/-- The quint s has no singleton site. x, y and u name the three triple
sites. The incidence masks distinguish the four other quints. -/
structure VoidMasks47 (z : Wide) (s a b c d : Edge) (x y u : Site) : Prop where
  rows : z.G = {s,a,b,c,d}
  sa : s ≠ a
  sb : s ≠ b
  sc : s ≠ c
  sd : s ≠ d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  xy : x ≠ y
  xu : x ≠ u
  yu : y ≠ u
  degree : (∑ p ∈ z.G, extra s p) = 2
  doubles : univ.filter (fun v => deg z.G v = 2) ⊆ s
  triples : univ.filter (fun v => deg z.G v = 3) = {x,y,u}
  maskX : star z.G x = {s,a,b}
  maskY : star z.G y = {a,c,d}
  maskU : star z.G u = {b,c,d}

/-- On s the degree sum is 10 plus the number of triples. Read by
intersections it is also 9 plus the repeated meetings at s. -/
theorem void_degree47 (h : Core47 z) (s : Edge) (hs : s ∈ z.G)
    (none : ∀ x ∈ s, deg z.G x ≠ 1) :
    (∑ p ∈ z.G, extra s p) = 2 ∧
    univ.filter (fun x => deg z.G x = 2) ⊆ s ∧
    (s.filter (fun x => deg z.G x = 3)).card = 1 := by
  obtain ⟨cnt,ord⟩ := z.count_sites47 h
  have tc := z.many_triples47 h
  have ta := z.few_triples47 h
  have six : ordered z.G = 6 := by omega
  have rev : (∑ q ∈ z.G, extra q s) = ∑ q ∈ z.G, extra s q := by
    apply sum_congr rfl
    intro q _
    simp [extra,eq_comm,inter_comm]
  have hi : (∑ q ∈ z.G, extra s q) ≤ 2 := by
    have er := ordered_erase47 z.G s hs
    have ne := z.no_fan47 h six s hs
    by_contra! bad
    apply ne
    omega
  have row (q : Edge) (hq : q ∈ z.G) :
      (s ∩ q).card = 1 + (if s = q then 4 else 0) + extra s q := by
    by_cases same : s = q
    · subst q; simp [extra,h.quints s hs]
    have meet := card_pos.mpr (z.hi s (z.high_in hs) q (z.high_in hq))
    rw [extra,ite_eq_right same,ite_eq_right same]
    omega
  have hits : (∑ x ∈ s, deg z.G x) = 9 + ∑ q ∈ z.G, extra s q := by
    rw [← Inverse.incidences_one,sum_congr rfl row]
    simp [sum_add_distrib,h.five,hs]
  have d (x : Site) (hx : x ∈ s) :
      deg z.G x = 2 + (if deg z.G x = 3 then 1 else 0) := by
    obtain ⟨lo,up⟩ := z.sites47 h x
    have ne := none x hx
    split <;> omega
  have per := sum_congr (s₂ := s) rfl d
  rw [hits,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,h.quints s hs] at per
  have split := z.site_sum47 h s
  rw [hits,h.quints s hs] at split
  have sub : s.filter (fun v => deg z.G v = 2) ⊆ univ.filter (fun v => deg z.G v = 2) :=
    filter_subset_filter _ (subset_univ _)
  have l := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨by omega,eq ▸ filter_subset _ _,by omega⟩

/-- Two distinct quints away from s can meet only at a triple site.
Indeed a double would have to contain s as well. -/
theorem void_inter47 (h : Core47 z) (s : Edge) (hs : s ∈ z.G)
    (doubles : univ.filter (fun x => deg z.G x = 2) ⊆ s)
    (a b : Edge) (ha : a ∈ z.G.erase s) (hb : b ∈ z.G.erase s) (ne : a ≠ b) :
    a ∩ b ⊆ univ.filter (fun x => deg z.G x = 3) := by
  intro x hx
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  obtain ⟨a0,ag⟩ := mem_erase.mp ha
  obtain ⟨b0,bg⟩ := mem_erase.mp hb
  have ma : a ∈ star z.G x := mem_filter.mpr ⟨ag,xa⟩
  have mb : b ∈ star z.G x := mem_filter.mpr ⟨bg,xb⟩
  have pair : ({a,b}:Family) ⊆ star z.G x := by simp [insert_subset_iff,ma,mb]
  have lo : 2 ≤ deg z.G x := by simpa [ne,deg] using card_le_card pair
  have hi := (z.sites47 h x).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra bad
  have xs := doubles (mem_filter.mpr ⟨mem_univ x,by omega⟩)
  have ms : s ∈ star z.G x := mem_filter.mpr ⟨hs,xs⟩
  have all : ({a,b,s}:Family) ⊆ star z.G x := by simp [insert_subset_iff,ma,mb,ms]
  have lt : 3 ≤ deg z.G x := by simpa [ne,a0,b0,deg] using card_le_card all
  omega

/-- Each triple off s misses just one of the four remaining quints. -/
private theorem omitted_quint (h : Core47 z) (s : Edge) (hs : s ∈ z.G)
    (y : Site) (dy : deg z.G y = 3) (ys : y ∉ s) :
    ∃ b ∈ z.G.erase s, y ∉ b ∧ ∀ p ∈ z.G.erase s, p ≠ b → y ∈ p := by
  have sub : star z.G y ⊆ z.G.erase s := by
    intro p hp
    obtain ⟨pg,yp⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun e => ys (e ▸ yp),pg⟩
  have num : (z.G.erase s \ star z.G y).card = 1 := by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hs,h.five,show (star z.G y).card = 3 from dy]
  obtain ⟨b,eq⟩ := card_eq_one.mp num
  have mem : b ∈ z.G.erase s \ star z.G y := by rw [eq]; simp
  obtain ⟨br,bn⟩ := mem_sdiff.mp mem
  refine ⟨b,br,fun yb => bn (mem_filter.mpr ⟨mem_of_mem_erase br,yb⟩),?_⟩
  intro p hp ne
  by_contra miss
  have bad : p ∈ z.G.erase s \ star z.G y := mem_sdiff.mpr ⟨hp,fun py => miss (mem_filter.mp py).2⟩
  rw [eq,mem_singleton] at bad
  exact ne bad

private theorem mask_eq (x : Site) (dx : deg z.G x = 3)
    (a b c : Edge) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ z.G) (hb : b ∈ z.G) (hc : c ∈ z.G)
    (xa : x ∈ a) (xb : x ∈ b) (xc : x ∈ c) : star z.G x = {a,b,c} := by
  have sub : ({a,b,c}:Family) ⊆ star z.G x := by
    simp [insert_subset_iff,star,ha,hb,hc,xa,xb,xc]
  exact (eq_of_subset_of_card_le sub (by rw [show (star z.G x).card = 3 from dx]; simp [ab,ac,bc])).symm

/-- The two triples outside s omit different rows. The two omitted
rows meet at its unique triple. This fixes all three masks. -/
theorem void_masks47 (h : Core47 z) (s : Edge) (hs : s ∈ z.G)
    (none : ∀ x ∈ s, deg z.G x ≠ 1) :
    ∃ a b c d : Edge, ∃ x y u : Site, VoidMasks47 z s a b c d x y u := by
  classical
  obtain ⟨r,ds,one⟩ := z.void_degree47 h s hs none
  obtain ⟨x,eq⟩ := card_eq_one.mp one
  have mem : x ∈ s.filter (fun x => deg z.G x = 3) := by rw [eq]; simp
  obtain ⟨xs,dx⟩ := mem_filter.mp mem
  let T : Edge := univ.filter (fun v => deg z.G v = 3)
  have mx : x ∈ T := mem_filter.mpr ⟨mem_univ _,dx⟩
  have tc : T.card = 3 := le_antisymm (z.few_triples47 h) (z.many_triples47 h)
  obtain ⟨y,u,yu,rest⟩ := card_eq_two.mp (show (T.erase x).card = 2 by rw [card_erase_of_mem mx,tc])
  have my : y ∈ T.erase x := by rw [rest]; simp
  have mu : u ∈ T.erase x := by rw [rest]; simp
  have yx := (mem_erase.mp my).1
  have ux := (mem_erase.mp mu).1
  have dy := (mem_filter.mp (mem_erase.mp my).2).2
  have du := (mem_filter.mp (mem_erase.mp mu).2).2
  have off (v) (hv : v ∈ T.erase x) : v ∉ s := by
    intro vs
    have bad : v ∈ s.filter (fun x => deg z.G x = 3) :=
      mem_filter.mpr ⟨vs,(mem_filter.mp (mem_erase.mp hv).2).2⟩
    rw [eq,mem_singleton] at bad
    exact (mem_erase.mp hv).1 bad
  have triples : T = {x,y,u} := by rw [← rest,insert_erase mx]
  obtain ⟨a,ha,ua,fromU⟩ := z.omitted_quint h s hs u du (off u mu)
  obtain ⟨b,hb,yb,fromY⟩ := z.omitted_quint h s hs y dy (off y my)
  have hit (p) (hp : p ∈ z.G.erase s) (q) (hq : q ∈ z.G.erase s) (ne : p ≠ q) :
      (x ∈ p ∧ x ∈ q) ∨ (y ∈ p ∧ y ∈ q) ∨ (u ∈ p ∧ u ∈ q) := by
    obtain ⟨v,hv⟩ := z.hi p (z.high_in (mem_of_mem_erase hp)) q (z.high_in (mem_of_mem_erase hq))
    have vt : v ∈ T := z.void_inter47 h s hs ds p q hp hq ne hv
    rw [triples,mem_insert,mem_insert,mem_singleton] at vt
    rcases vt with rfl|rfl|rfl <;> simp [(mem_inter.mp hv).1,(mem_inter.mp hv).2]
  have ab : a ≠ b := by
    intro same
    subst b
    have sub : z.G.erase s ⊆ star z.G x := by
      intro p hp
      have xp : x ∈ p := by
        by_cases e : p = a
        · subst p
          obtain ⟨q,hq⟩ := card_pos.mp
            (show 0 < ((z.G.erase s).erase a).card by
              rw [card_erase_of_mem ha,card_erase_of_mem hs,h.five]; decide)
          rcases hit q (mem_of_mem_erase hq) a ha (mem_erase.mp hq).1 with xy|yy|uu
          · exact xy.2
          · exact (yb yy.2).elim
          · exact (ua uu.2).elim
        exact ((hit p hp a ha e).resolve_right (by tauto)).1
      exact mem_filter.mpr ⟨mem_of_mem_erase hp,xp⟩
    have num := card_le_card sub
    rw [card_erase_of_mem hs,h.five,show (star z.G x).card = 3 from dx] at num
    omega
  have together : x ∈ a ∧ x ∈ b := (hit a ha b hb ab).resolve_right (by tauto)
  have br : b ∈ (z.G.erase s).erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  obtain ⟨c,d,cd,pair⟩ := card_eq_two.mp
    (show (((z.G.erase s).erase a).erase b).card = 2 by
      rw [card_erase_of_mem br,card_erase_of_mem ha,card_erase_of_mem hs,h.five])
  have mc : c ∈ ((z.G.erase s).erase a).erase b := by rw [pair]; simp
  have md : d ∈ ((z.G.erase s).erase a).erase b := by rw [pair]; simp
  obtain ⟨cb,mc'⟩ := mem_erase.mp mc
  obtain ⟨db,md'⟩ := mem_erase.mp md
  obtain ⟨ca,hc⟩ := mem_erase.mp mc'
  obtain ⟨da,hd⟩ := mem_erase.mp md'
  obtain ⟨as',ag⟩ := mem_erase.mp ha
  obtain ⟨bs,bg⟩ := mem_erase.mp hb
  obtain ⟨cs,cg⟩ := mem_erase.mp hc
  obtain ⟨ds',dg⟩ := mem_erase.mp hd
  have rows : z.G = {s,a,b,c,d} := by rw [← pair,insert_erase br,insert_erase ha,insert_erase hs]
  exact ⟨a,b,c,d,x,y,u,rows,as'.symm,bs.symm,cs.symm,ds'.symm,ab,ca.symm,da.symm,
    cb.symm,db.symm,cd,yx.symm,ux.symm,yu,r,ds,triples,
    z.mask_eq x dx s a b as'.symm bs.symm ab hs ag bg xs together.1 together.2,
    z.mask_eq y dy a c d ca.symm da.symm cd ag cg dg (fromY a ha ab) (fromY c hc cb) (fromY d hd db),
    z.mask_eq u du b c d cb.symm db.symm cd bg cg dg (fromU b hb ab.symm) (fromU c hc ca) (fromU d hd da)⟩

end Stars15.Wide
end

-- VoidPairs47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide) {s a b c d : Edge} {x y u : Site}

/-- The two meetings of c and d consume the whole off-s repeat budget. -/
theorem void_pairs47 (h : Core47 z) (v : VoidMasks47 z s a b c d x y u) :
    extra a b = 0 ∧ extra a c = 0 ∧ extra a d = 0 ∧
    extra b c = 0 ∧ extra b d = 0 ∧ extra c d = 1 := by
  have hs : s ∈ z.G := by simp [v.rows]
  have rows : z.G.erase s = {a,b,c,d} := by
    rw [v.rows,erase_insert (by simp [v.sa,v.sb,v.sc,v.sd])]
  have sum4 (f : Edge → ℕ) : ∑ r ∈ z.G.erase s, f r = f a + (f b + (f c + f d)) := by
    rw [rows,sum_insert (by simp [v.ab,v.ac,v.ad] : a ∉ ({b,c,d}:Family)),
      sum_insert (by simp [v.bc,v.bd] : b ∉ ({c,d}:Family)),sum_pair v.cd]
  have sym (p q : Edge) : extra p q = extra q p := by simp [extra,eq_comm,inter_comm]
  have self (p : Edge) : extra p p = 0 := by simp [extra]
  have off : ordered (z.G.erase s) = 2 := by
    have rev : (∑ q ∈ z.G, extra q s) = ∑ q ∈ z.G, extra s q :=
      sum_congr rfl (fun q _ => sym q s)
    have eq := ordered_erase47 z.G s hs
    rw [rev,v.degree] at eq
    have ord := (z.count_sites47 h).2
    rw [v.triples] at ord
    simp [v.xy,v.xu,v.yu] at ord
    omega
  have yy : y ∈ c ∩ d := mem_inter.mpr
    ⟨(mem_filter.mp (show c ∈ star z.G y by simp [v.maskY])).2,
      (mem_filter.mp (show d ∈ star z.G y by simp [v.maskY])).2⟩
  have uu : u ∈ c ∩ d := mem_inter.mpr
    ⟨(mem_filter.mp (show c ∈ star z.G u by simp [v.maskU])).2,
      (mem_filter.mp (show d ∈ star z.G u by simp [v.maskU])).2⟩
  have pair : ({y,u}:Edge) ⊆ c ∩ d := by simp only [insert_subset_iff,singleton_subset_iff,yy,uu,and_self]
  have cd : 2 ≤ (c ∩ d).card := by simpa [v.yu] using card_le_card pair
  have pos : 1 ≤ extra c d := by rw [extra,ite_eq_right v.cd]; omega
  simp only [ordered,sum4,self,sym b a,sym c a,sym d a,sym c b,sym d b,sym d c] at off
  omega

/-- When p is c or d and meets s once, remove its two triple sites and
the unique point shared with s. All remaining points are singletons. -/
theorem void_single47 (h : Core47 z) (v : VoidMasks47 z s a b c d x y u)
    (p : Edge) (hp : p = c ∨ p = d) (clean : extra s p = 0) :
    ∃ i j k : Site, i ≠ j ∧ star z.G i = {p} ∧ star z.G j = {p} ∧ star z.G k = {p,s} := by
  have hs : s ∈ z.G := by simp [v.rows]
  have pg : p ∈ z.G := by rcases hp with rfl|rfl <;> simp [v.rows]
  have sp : s ≠ p := by rcases hp with rfl|rfl <;> exact (by first | exact v.sc | exact v.sd)
  have noX : x ∉ p := by
    intro xp
    have bad : p ∈ star z.G x := mem_filter.mpr ⟨pg,xp⟩
    rw [v.maskX] at bad
    rcases hp with rfl|rfl
    · simp [v.sc.symm,v.ac.symm,v.bc.symm] at bad
    · simp [v.sd.symm,v.ad.symm,v.bd.symm] at bad
  have hit := card_pos.mpr (z.hi s (z.high_in hs) p (z.high_in pg))
  rw [extra,ite_eq_right sp] at clean
  obtain ⟨k,eq⟩ := card_eq_one.mp (show (s ∩ p).card = 1 by omega)
  have mk : k ∈ s ∩ p := by simp [eq]
  obtain ⟨ks,kp⟩ := mem_inter.mp mk
  have pair : ({p,s}:Family) ⊆ star z.G k := by simp [insert_subset_iff,star,kp,ks,pg,hs]
  have low : deg z.G k ≤ 2 := by
    by_contra! big
    have high := (z.sites47 h k).2
    have t : k ∈ univ.filter (fun v => deg z.G v = 3) := mem_filter.mpr ⟨mem_univ _,by omega⟩
    rw [v.triples,mem_insert,mem_insert,mem_singleton] at t
    have sk : s ∈ star z.G k := mem_filter.mpr ⟨hs,ks⟩
    rcases t with rfl|rfl|rfl
    · exact noX kp
    · simp [v.maskY,v.sa,v.sc,v.sd] at sk
    · simp [v.maskU,v.sb,v.sc,v.sd] at sk
  have tk : star z.G k = {p,s} := (eq_of_subset_of_card_le pair
    (by simpa [deg,sp.symm] using low)).symm
  have many : 1 < (p \ {y,u,k}).card := by
    have count := card_sdiff_add_card_inter p ({y,u,k}:Edge)
    have le := card_le_card (inter_subset_right (s₁:=p) (s₂:=({y,u,k}:Edge)))
    have three : ({y,u,k}:Edge).card ≤ 3 := by
      have := card_insert_le y ({u,k}:Edge)
      have := card_insert_le u ({k}:Edge)
      simp only [card_singleton] at *
      omega
    rw [h.quints p pg] at count
    omega
  have single (t : Site) (ht : t ∈ p \ {y,u,k}) : star z.G t = {p} := by
    obtain ⟨tp,out⟩ := mem_sdiff.mp ht
    simp only [mem_insert,mem_singleton,not_or] at out
    have small : deg z.G t ≤ 1 := by
      have hi := (z.sites47 h t).2
      by_contra! big
      rcases (show deg z.G t = 2 ∨ deg z.G t = 3 by omega) with two|three
      · have ts := v.doubles (mem_filter.mpr ⟨mem_univ t,two⟩)
        have same : t ∈ s ∩ p := mem_inter.mpr ⟨ts,tp⟩
        rw [eq,mem_singleton] at same
        exact out.2.2 same
      · have mt : t ∈ univ.filter (fun v => deg z.G v = 3) := mem_filter.mpr ⟨mem_univ _,three⟩
        rw [v.triples,mem_insert,mem_insert,mem_singleton] at mt
        rcases mt with rfl|rfl|rfl
        · exact noX tp
        · exact out.1 rfl
        · exact out.2.1 rfl
    have sub : ({p}:Family) ⊆ star z.G t := singleton_subset_iff.mpr (mem_filter.mpr ⟨pg,tp⟩)
    exact (eq_of_subset_of_card_le sub (by simpa [deg] using small)).symm
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
  exact ⟨i,j,k,ne,single i hi,single j hj,tk⟩

end Stars15.Wide
end
