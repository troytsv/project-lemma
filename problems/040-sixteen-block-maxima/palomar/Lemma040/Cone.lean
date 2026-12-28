module

public import Lemma040.Quick

@[expose] public section

namespace Cov.Cone

/-- Bit x is set if mask x has at least k common labels with a on [0,n).
    The first half of the plane has the new label absent. -/
def atleast (a n k : Nat) : Nat :=
  match n with
  | 0 => if k = 0 then 1 else 0
  | n+1 =>
    let smaller := atleast a n k
    let bigger := if a.testBit n then atleast a n (k-1) else smaller
    smaller ||| (bigger <<< (2^n))

theorem zero_step {a k x : Nat} (b : (atleast a 0 k).testBit x = true) :
    x < 2^0 ∧ k ≤ count 0 (x &&& a) := by
  by_cases e : k = 0
  · simp only [atleast, e, ite_true, Nat.testBit_one_eq_true_iff_self_eq_zero] at b
    simp [e, b]
  simp [atleast, e] at b

theorem hit {a n k x : Nat} (b : (atleast a n k).testBit x = true) :
    x < 2^n ∧ k ≤ count n (x &&& a) := by
  induction n generalizing k x with
  | zero => exact zero_step b
  | succ n ih =>
    rw [atleast, Nat.testBit_or, Bool.or_eq_true] at b
    rcases b with lo | hi
    · have hh := ih lo
      rw [count_succ, Nat.pow_succ]
      omega
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨xl, test⟩ := hi
    have tail : (atleast a n (if a.testBit n then k-1 else k)).testBit (x - 2^n) = true := by
      cases b : a.testBit n <;> simpa only [b, Bool.false_eq_true, ite_false, ite_true] using test
    obtain ⟨ub, lower⟩ := ih tail
    have xu : x < 2^(n+1) := by rw [Nat.pow_succ]; omega
    have same : count n (x &&& a) = count n ((x - 2^n) &&& a) := by
      apply count_congr
      intro i hi
      rw [Nat.testBit_and, Nat.testBit_and, ← Nat.testBit_two_pow_add_gt hi (x - 2^n),
        Nat.add_sub_of_le xl]
    refine ⟨xu, ?_⟩
    rw [count_succ, Nat.testBit_and, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt xl xu, same]
    cases be : a.testBit n <;> simp [be] at lower ⊢ <;> omega

theorem coeff_eq (x a : Nat) : coeff x a = count 16 (x &&& a) - 1 := by
  simp only [coeff, count, Nat.testBit_and]

theorem coeff_symm (x a : Nat) : coeff x a = coeff a x := by
  rw [coeff_eq, coeff_eq, Nat.and_comm]

theorem coeff_diag {x : Nat} (h : Four x) : coeff x x = 3 := by
  rw [coeff_eq, Nat.and_self, h.2]

def dominates (A : List Nat) (x y : Nat) : Prop :=
  ∀ a ∈ A, coeff y a ≤ coeff x a

/-- Intersect the necessary planes. No restriction is needed when the
    coefficient in the certificate is zero. -/
def upward (y : Nat) : List Nat → Nat
  | [] => layer 16 4
  | a :: A =>
    let d := fastCoeff y a
    if d = 0 then upward y A else upward y A &&& atleast a 16 (d + 1)

theorem dominates_of_hit {y x A} (hit' : (upward y A).testBit x = true) :
    dominates A x y := by
  induction A with
  | nil => simp [dominates]
  | cons a A ih =>
    simp only [upward, fastCoeff_eq] at hit'
    have step : coeff y a ≤ coeff x a ∧ (upward y A).testBit x = true := by
      split at hit'
      next e => exact ⟨e ▸ Nat.zero_le _, hit'⟩
      next =>
        rw [Nat.testBit_and, Bool.and_eq_true] at hit'
        have le := (hit hit'.2).2
        refine ⟨?_, hit'.1⟩
        rw [coeff_eq x a]
        omega
    intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · exact step.1
    exact ih step.2 b mem

theorem mono {A x y} (h : dominates A x y) (w : List Nat) :
    column A w y ≤ column A w x := by
  induction A generalizing w with
  | nil => exact Nat.le_refl _
  | cons a A ih =>
    cases w with
    | nil => simp [column]
    | cons z ws =>
      rw [column_cons, column_cons, coeff_symm a y, coeff_symm a x]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (h a (.head _)))
        (ih (fun b hb => h b (.tail a hb)) ws)

/-- A rejected extension rejects its whole upward cone of contact vectors. -/
theorem reuse {p q A x y d w}
    (good : Good A x) (diag : coeff y y ≤ 3) (more : dominates A x y)
    (old : dual p q (y :: A) d w = true) : dual p q (x :: A) d w = true := by
  simp only [dual, Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq] at old ⊢
  obtain ⟨pos, len, cost, test⟩ := old
  refine ⟨pos, len, cost, ?_⟩
  cases w with
  | nil => simp at len
  | cons a w =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · have b := test y (.head _)
      rw [column_cons] at b ⊢
      exact Nat.le_trans b (Nat.add_le_add (Nat.mul_le_mul_right _
        (by rw [coeff_diag good.1]; exact diag)) (mono more w))
    have b := test z (.tail _ mem)
    rw [column_cons] at b ⊢
    exact Nat.le_trans b (Nat.add_le_add (Nat.mul_le_mul_right _ (more z mem)) (Nat.le_refl _))

open Pack

def region (A : List Nat) : List Nat → Nat
  | [] => 0
  | n::ns => upward (low n) A ||| region A ns

theorem in_region {A cuts x} (b : (region A cuts).testBit x = true) :
    ∃ n ∈ cuts, dominates A x (low n) := by
  induction cuts with
  | nil => simp [region] at b
  | cons a cuts ih =>
    rw [region, Nat.testBit_or, Bool.or_eq_true] at b
    rcases b with first | rest
    · exact ⟨a, .head _, dominates_of_hit first⟩
    obtain ⟨n, hn, cover⟩ := ih rest
    exact ⟨n, .tail _ hn, cover⟩

def test (p q : Nat) (A : List Nat) (n : Nat) : Bool :=
  decide (fastCoeff (low n) (low n) ≤ 3) &&
    bound p q (low n :: A) (denom n) (ys A n)

def complete (A : List Nat) (cuts images : List Nat) : Bool :=
  let f := layer 16 4
  (f &&& (excluded A ||| (region A cuts ||| marks (images.map low)))) == f

def verify (p q : Nat) (A : List Nat) (B : List (List Nat)) (cuts images : List Nat) : Bool :=
  complete A cuts images && (cuts.all (test p q A) && images.all (link A B))

theorem sound {p q A B cuts images} (ok : verify p q A B cuts images = true) :
    Routes p q A B := by
  intro x g
  obtain ⟨allx, h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨reject, good⟩ := Bool.and_eq_true_iff.mp h
  have hx : (layer 16 4).testBit x = true := by
    rw [← g.1.2]; exact layer_hit g.1.1
  have eq := congrArg (fun y : Nat => y.testBit x) (eq_of_beq allx)
  change (layer 16 4 &&& (excluded A ||| (region A cuts ||| marks (images.map low)))).testBit x =
    (layer 16 4).testBit x at eq
  simp only [Nat.testBit_and, Nat.testBit_or, excluded_spec g, hx, Bool.true_and, Bool.false_or,
    Bool.or_eq_true] at eq
  rcases eq with cut | mapped
  · obtain ⟨n, hn, more⟩ := in_region cut
    have b := List.all_eq_true.mp reject n hn
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, fastCoeff_eq, bound_eq] at b
    exact Or.inl ⟨_, _, reuse g b.1 more b.2⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (marks_hit mapped)
  exact Or.inr (linked (List.all_eq_true.mp good n hn))

end Cov.Cone
