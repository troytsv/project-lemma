import EightBase

/-! Packed obligations. Only bit 20*x+19 is observed for a mask x.
The closure bit bypasses all contact tests. The high size ceiling applies
only to ordinary steps, since a direct price must test both sizes at once. -/
namespace Eight
open Column
set_option autoImplicit false

private def marks : Nat := half * ones 16

private def below (p : List Nat) (d : Nat) : Nat :=
  marks ^^^ (marks &&& flags p d)

private def band (a b : Nat) : Nat :=
  flags (List.replicate 16 1) a &&& below (List.replicate 16 1) (b+1)

private def contact (s : Pos) (y : Nat) : Nat :=
  let d := cost (rems s) y + 2 - left s
  flags (bitrow y) 1 &&& (if d ≤ count y then below (bitrow y) d else marks)

private def contacts (s : Pos) : List Nat → Nat
  | [] => marks
  | y :: ys => contact s y &&& contacts s ys

private def lowWord (s : Pos) (f : Fee) : Nat :=
  if allLow s.paid then
    band 4 4 &&& (flags (rems s) (left s + 3) &&&
      ((if s.tag = 9 then col 0 else below (full s) 1) &&&
       (if 10 ≤ s.tag then below f.q (f.c * 4 + f.u) else marks)))
  else 0

private def ceiling (s : Pos) : Nat :=
  if 10 ≤ s.tag then 16 else min 16 ((rems s).sum - 5 * (left s - 1))

private def slices (f : Fee) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if 4 ≤ n then
      (band (n+1) (n+1) &&& below f.q (f.c * (n+1) + f.u)) ||| slices f n
    else 0

private def highWord (s : Pos) (f : Fee) : Nat :=
  if s.tag = 9 then 0
  else if ceiling s < 5 then 0
  else if f.c = 0 then band 5 (ceiling s) &&& below f.q f.u
  else slices f (ceiling s)

def demand (s : Pos) (f : Fee) : Nat :=
  (if s.tag = 9 then half else 0) |||
    (contacts s s.paid &&& (lowWord s f ||| highWord s f))

private theorem marks_hit {x : Nat} (hx : x < 2^16) :
    marks.testBit (index x) = true := all_guard x hx

private theorem below_hit {p : List Nat} {d x : Nat} (hx : x < 2^16)
    (hp : p.length = 16) (hs : p.sum < half) (hd : d ≤ half) (lt : cost p x < d) :
    (below p d).testBit (index x) = true := by
  have no : (flags p d).testBit (index x) = false := by
    cases e : (flags p d).testBit (index x) with
    | false => rfl
    | true =>
      have := (flag p d x hp hx hs hd).mp e
      omega
  rw [below, Nat.testBit_xor, Nat.testBit_and, marks_hit hx, no] <;> rfl

private theorem band_hit {a b x : Nat} (hx : x < 2^16)
    (ha : a ≤ count x) (hb : count x ≤ b) (hd : b ≤ 16) :
    (band a b).testBit (index x) = true := by
  rw [band, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · exact (flag (List.replicate 16 1) a x (by decide) hx (by decide)
      (by unfold half; omega)).mpr ha
  · exact below_hit (p := List.replicate 16 1) (d := b+1) hx (by decide)
      (by decide) (by unfold half; omega) (Nat.lt_succ_of_le hb)

private theorem vec_bound (g : Nat → Nat) (n : Nat) (h : ∀ i, g i ≤ n) :
    (vec g).sum ≤ 16 * n := by
  have aux : ∀ L : List Nat, (L.map g).sum ≤ L.length * n := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h i
      omega
  simpa only [vec, List.length_range] using aux (List.range 16)

private theorem rem_bound (s : Pos) : (rems s).sum ≤ 128 :=
  vec_bound (fun j => 8 - occ s.paid j) 8 (by intro i; omega)

private theorem cost_bound (p : List Nat) (x : Nat) : cost p x ≤ p.sum := by
  have aux : ∀ L : List Nat, tally x L ≤ L.sum := by
    intro L
    induction L with
    | nil => simp [tally]
    | cons a L ih => rw [tally, List.sum_cons]; split <;> omega
  simpa only [cost, List.sum_reverse] using aux p.reverse

private def bitsRev (y n : Nat) :=
  ((List.range n).map fun i => if y.testBit i then (1 : Nat) else 0).reverse

private theorem meet_cost (x y n : Nat)
    (h : ∃ i < n, x.testBit i = true ∧ y.testBit i = true) :
    1 ≤ tally x (bitsRev y n) := by
  induction n with
  | zero => obtain ⟨_,hi,_⟩ := h; omega
  | succ n ih =>
    have step : bitsRev y (n+1) = (if y.testBit n then 1 else 0) :: bitsRev y n := by
      simp [bitsRev, List.range_succ]
    have len : (bitsRev y n).length = n := by simp [bitsRev]
    rw [step, tally, len]
    obtain ⟨i,hi,hx,hy⟩ := h
    by_cases e : i = n
    · subst i
      rw [ite_eq_left hx, ite_eq_left hy]
      omega
    · have := ih ⟨i,by omega,hx,hy⟩
      omega

private theorem contact_hit {s : Pos} {x y : Nat} (hx : x < 2^16)
    (meet : intersects x y)
    (upper : cost (bitrow y) x + left s ≤ cost (rems s) y + 1) :
    (contact s y).testBit (index x) = true := by
  have len : (bitrow y).length = 16 := by simp [bitrow, vec]
  have small : (bitrow y).sum < half := by
    have h : (bitrow y).sum ≤ 16 :=
      vec_bound (fun j => if y.testBit j then 1 else 0) 1 (by intro j; split <;> decide)
    unfold half
    omega
  simp only [contact, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · exact (flag (bitrow y) 1 x len hx small (by decide)).mpr (meet_cost x y 16 meet)
  · split
    · apply below_hit hx len small
      · have hr := rem_bound s
        have hc := cost_bound (rems s) y
        unfold half
        omega
      · omega
    · exact marks_hit hx

private theorem contacts_hit {s : Pos} {x : Nat} (hx : x < 2^16) (L : List Nat)
    (fit : ∀ y ∈ L, intersects x y ∧ cost (bitrow y) x + left s ≤ cost (rems s) y + 1) :
    (contacts s L).testBit (index x) = true := by
  induction L with
  | nil => exact marks_hit hx
  | cons y L ih =>
    rw [List.forall_mem_cons] at fit
    rw [contacts, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨contact_hit hx fit.1.1 fit.1.2, ih fit.2⟩

private def priced (f : Fee) : Prop :=
  f.q.length = 16 ∧ f.q.sum < half ∧ f.c * 16 + f.u ≤ half

private theorem priced_of_shape {s : Pos} {f : Fee}
    (ok : Eight.shape s f = true) (ht : s.tag ≠ 9) : priced f := by
  simp only [Eight.shape, Bool.and_eq_true, beq_iff_eq, ht, ite_false,
    decide_eq_true_eq, and_assoc] at ok
  obtain ⟨_,_,_,_,a,b,c,_⟩ := ok
  exact ⟨a,b,c⟩

private theorem cheap_hit {f : Fee} {x k : Nat} (hx : x < 2^16)
    (price : priced f) (eq : count x = k) (hk : k ≤ 16) (hc : cheap f x) :
    (below f.q (f.c * k + f.u)).testBit (index x) = true := by
  apply below_hit hx price.1 price.2.1
  · have := Nat.mul_le_mul_left f.c hk
    have lim := price.2.2
    omega
  · simpa only [cheap, eq] using hc

private theorem low_hit {s : Pos} {f : Fee} {x : Nat}
    (hx : x < 2^16) (ok : Eight.shape s f = true)
    (hl : NextLow s x) (hc : 10 ≤ s.tag → cheap f x) :
    (lowWord s f).testBit (index x) = true := by
  obtain ⟨h4,hal,hrem,hbit⟩ := hl
  rw [lowWord, ite_eq_left hal]
  simp only [Nat.testBit_and, Bool.and_eq_true]
  refine ⟨band_hit hx (by omega) (by omega) (by decide), ?_, ?_, ?_⟩
  · exact (flag (rems s) (left s + 3) x (by simp [rems, vec]) hx
      (by have := rem_bound s; unfold half; omega)
      (by unfold left half; omega)).mpr hrem
  · by_cases ht : s.tag = 9
    · rw [ite_eq_left ht] at hbit
      rw [ite_eq_left ht, col_bit x 0 hx (by decide)]
      exact hbit
    · rw [ite_eq_right ht] at hbit
      rw [ite_eq_right ht]
      refine below_hit (p := full s) (d := 1) hx (by simp [full, vec]) ?_
        (by decide) (by omega)
      have h : (full s).sum ≤ 16 :=
        vec_bound (fun j => if s.tag % 10 ≤ occ s.paid j then 1 else 0) 1
          (by intro j; split <;> decide)
      unfold half
      omega
  · split
    · exact cheap_hit hx (priced_of_shape ok (by omega)) h4 (by decide) (hc (by omega))
    · exact marks_hit hx

private theorem slices_hit {f : Fee} {x : Nat} (hx : x < 2^16)
    (price : priced f) (hc : cheap f x) (lo : 5 ≤ count x)
    (k : Nat) (hi : count x ≤ k) (lim : k ≤ 16) :
    (slices f k).testBit (index x) = true := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [slices, ite_eq_left (show 4 ≤ n by omega), Nat.testBit_or, Bool.or_eq_true]
    by_cases he : count x = n+1
    · left
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨band_hit hx (by omega) hi lim, cheap_hit hx price he lim hc⟩
    · right
      exact ih (by omega) (by omega)

private theorem high_hit {s : Pos} {f : Fee} {x : Nat}
    (hx : x < 2^16) (ok : Eight.shape s f = true) (ht : s.tag ≠ 9)
    (lo : 5 ≤ count x) (hi : count x ≤ 16) (hc : cheap f x)
    (reserve : s.tag < 10 → count x + 5 * (left s - 1) ≤ (rems s).sum) :
    (highWord s f).testBit (index x) = true := by
  have cap : count x ≤ ceiling s ∧ ceiling s ≤ 16 := by
    unfold ceiling
    split
    · exact ⟨hi, Nat.le_refl _⟩
    · have := reserve (by omega)
      rw [Nat.min_def]
      split <;> omega
  have price := priced_of_shape ok ht
  rw [highWord, ite_eq_right ht, ite_eq_right (show ¬ ceiling s < 5 by omega)]
  by_cases hz : f.c = 0
  · rw [ite_eq_left hz, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨band_hit hx lo cap.1 cap.2, ?_⟩
    apply below_hit hx price.1 price.2.1
    · have := price.2.2
      omega
    · simpa only [cheap, hz, Nat.zero_mul, Nat.zero_add] using hc
  · rw [ite_eq_right hz]
    exact slices_hit hx price hc lo _ cap.1 cap.2

theorem demand_hit {s : Pos} {f : Fee} {x : Nat}
    (ok : Eight.shape s f = true) (h : Need s f x) :
    (demand s f).testBit (Column.index x) = true := by
  obtain ⟨hx,h⟩ := h
  rw [demand, Nat.testBit_or, Bool.or_eq_true]
  rcases h with ⟨ht,rfl⟩ | ⟨fit,more⟩
  · left
    rw [ite_eq_left ht] <;> decide
  · right
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true]
    refine ⟨contacts_hit hx s.paid fit, ?_⟩
    rcases more with ⟨hl,hc⟩ | ⟨ht,lo,hi,hc,reserve⟩
    · exact Or.inl (low_hit hx ok hl hc)
    · exact Or.inr (high_hit hx ok ht lo hi hc reserve)

end Eight
