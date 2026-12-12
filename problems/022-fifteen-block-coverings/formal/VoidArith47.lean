import Single47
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
