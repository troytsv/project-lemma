module

public import Lemma040.EPShape

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Incidence

/-- A selected label is a line. A mask in nine is a point, given by its pencil. -/
def d (X P : Mask) : Nat := (X ∩ P).card
def s (X : Mask) (i : Nat) : Nat := d X (lines i)
def onLine (x : Nat) : Family := nine.filter (fun P => x ∈ P)
def doubles (X : Mask) : Nat := (nine.filter (fun P => d X P = 2)).card

/-- The fixed geometry only needs the lines and pairs of lines. -/
theorem table : ∀ i ∈ range 4, ∀ x ∈ lines i, ∀ y ∈ range 12,
    ((onLine x).filter (fun P => y ∈ P)).card + (if y ∈ lines i then 1 else 0) =
      1 + (if x = y then 3 else 0) := by decide +kernel

theorem through : ∀ x ∈ range 12, (onLine x).card = 3 := by decide +kernel

theorem direction : ∀ x ∈ range 12, x/3 ∈ range 4 ∧ x ∈ lines (x/3) ∧
    (range 4).filter (fun i => x ∈ lines i) = {x/3} := by decide +kernel

theorem point : ∀ P ∈ nine, P.card = 4 ∧ (P ∩ ninth).Nonempty := by decide +kernel

theorem eight_size : eight.card = 8 := by decide +kernel
theorem ninth_new : ninth ∉ eight := by decide +kernel

variable {X : Mask}

/-- Sum an incidence statistic over points, then over the selected lines. -/
theorem swap {α : Type} (A : Finset α) (M : α → Mask) (X : Mask) (f : α → Nat) :
    ∑ a ∈ A, d X (M a) * f a = ∑ x ∈ X, ∑ a ∈ A.filter (fun a => x ∈ M a), f a := by
  calc
    _ = ∑ a ∈ A, ∑ x ∈ X, if x ∈ M a then f a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, sum_const, Nat.nsmul_eq_mul, d]
    _ = _ := by rw [sum_comm]; simp only [sum_filter]

theorem first (sub : X ⊆ range 12) : (∑ P ∈ nine, d X P) = X.card * 3 := by
  have eq := swap nine (fun P => P) X (fun _ => 1)
  simp only [mul_one, ← card_eq_sum_ones] at eq
  rw [eq, ← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => through x (sub hx)

theorem dirs (sub : X ⊆ range 12) : (∑ i ∈ range 4, s X i) = X.card := by
  have eq := swap (range 4) lines X (fun _ => 1)
  simp only [mul_one] at eq
  unfold s
  rw [eq, card_eq_sum_ones X]
  refine sum_congr rfl fun x hx => ?_
  rw [(direction x (sub hx)).2.2, sum_singleton]

theorem local_sum (sub : X ⊆ range 12) {i x : Nat} (hi : i ∈ range 4) (hx : x ∈ lines i) :
    (∑ P ∈ onLine x, d X P) + s X i = X.card + if x ∈ X then 3 else 0 := by
  have eq := swap (onLine x) (fun P => P) X (fun _ => 1)
  simp only [mul_one, ← card_eq_sum_ones] at eq
  have h := sum_congr (s₁ := X) rfl (fun y hy => table i hi x hx y (sub hy))
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
      ← card_eq_sum_ones, ← card_eq_sum_ones, sum_ite_eq] at h
  rw [eq]
  exact h

/-- The point and parallel-class second moments count all ordered pairs of selected
lines. The diagonal contributes three additional point incidences per line. -/
theorem moments (sub : X ⊆ range 12) :
    (∑ P ∈ nine, d X P * d X P) + (∑ i ∈ range 4, s X i * s X i) =
      X.card * (X.card + 3) := by
  unfold s
  rw [swap nine (fun P => P) X (d X), swap (range 4) lines X (fun i => d X (lines i)),
      ← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨a,b,c⟩ := direction x (sub hx)
  rw [c, sum_singleton]
  exact (local_sum sub a b).trans (by rw [ite_eq_left hx])

theorem count_eight (sub : X ⊆ range 12) :
    d X ninth + (∑ P ∈ eight, d X P) = X.card * 3 := by
  simpa only [nine, sum_insert ninth_new] using first sub

theorem lower (sub : X ⊆ range 12) (hit : Hit X) : 3 ≤ X.card := by
  have h : (∑ _P ∈ eight, 1 : Nat) ≤ ∑ P ∈ eight, d X P :=
    sum_le_sum fun P hp => card_pos.mpr (hit P hp)
  rw [← card_eq_sum_ones, eight_size] at h
  have := count_eight sub
  omega

/-- The only possible uncovered point. -/
def gap (X : Mask) : Nat := if d X ninth = 0 then 1 else 0

theorem holes (hit : Hit X) (P : Mask) (hp : P ∈ nine) :
    (if d X P = 0 then 1 else 0) = if ninth = P then gap X else 0 := by
  by_cases h : ninth = P
  · subst P
    simp [gap]
  rw [ite_eq_right h]
  have a : P ∈ eight := (mem_insert.mp hp).resolve_left (Ne.symm h)
  have b : 0 < d X P := card_pos.mpr (hit P a)
  exact ite_eq_right (Nat.ne_of_gt b)

/-- Any unselected parallel must have all but at most the hole covered
by transverse lines. -/
theorem transverse (sub : X ⊆ range 12) (hit : Hit X) (free : Free X)
    (i : Nat) (hi : i ∈ range 4) : s X i + 3 ≤ X.card + gap X := by
  obtain ⟨x,hx,out⟩ := not_subset.mp (free i hi)
  have core := (show ∀ j ∈ range 4, lines j ⊆ range 12 by decide +kernel) i hi hx
  have loc := local_sum sub hi hx
  rw [ite_eq_right out] at loc
  have h : (∑ _P ∈ onLine x, 1 : Nat) ≤
      ∑ P ∈ onLine x, (d X P + if ninth = P then gap X else 0) := by
    refine sum_le_sum fun P hp => ?_
    rw [← holes hit P (mem_filter.mp hp).1]
    split <;> omega
  rw [← card_eq_sum_ones, through x core, sum_add_distrib, sum_ite_eq] at h
  split at h <;> omega

/-- At a point of degree 1, 2 or 3 the difference between 4d and d²
is three, plus one more for degree two. -/
theorem balance (sub : X ⊆ range 12) (hit : Hit X)
    (cap : ∀ P ∈ nine, d X P ≤ 3) :
    X.card * (X.card + 3) + 27 + doubles X =
      12 * X.card + (∑ i ∈ range 4, s X i * s X i) + 3 * gap X := by
  have h : (∑ P ∈ nine, (d X P * d X P + 3 + if d X P = 2 then 1 else 0)) =
      ∑ P ∈ nine, (4 * d X P + 3 * (if ninth = P then gap X else 0)) := by
    refine sum_congr rfl fun P hp => ?_
    rw [← holes hit P hp]
    have a := cap P hp
    have : d X P = 0 ∨ d X P = 1 ∨ d X P = 2 ∨ d X P = 3 := by omega
    rcases this with e|e|e|e <;> rw [e] <;> decide
  have c : nine.card = 9 := by decide +kernel
  have hn : ninth ∈ nine := mem_insert_self _ _
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, c,
      ← sum_filter, ← card_eq_sum_ones, ← mul_sum, ← mul_sum, first sub, sum_ite_eq, ite_eq_left hn] at h
  have a := moments sub
  unfold doubles
  omega

theorem cap_of_no (no : ¬ ∃ P ∈ nine, P ⊆ X) : ∀ P ∈ nine, d X P ≤ 3 := by
  intro P hp
  by_contra big
  have lim := (point P hp).1
  unfold d at big
  have eq : X ∩ P = P := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact no ⟨P,hp,inter_eq_right.mp eq⟩

/-- Three selected lines, or four covering all nine points, without a full
parallel class would have at most one line of each direction. -/
theorem sparse (sub : X ⊆ range 12) (hit : Hit X) (free : Free X)
    (size : X.card + gap X = 4 ∨ X.card = 3) : ∃ P ∈ nine, P ⊆ X := by
  by_contra no
  have sq : (∑ i ∈ range 4, s X i * s X i) = X.card := by
    refine Eq.trans (sum_congr rfl ?_) (dirs sub)
    intro i hi
    have a := transverse sub hit free i hi
    have g : gap X ≤ 1 := by unfold gap; split <;> omega
    have : s X i = 0 ∨ s X i = 1 := by omega
    rcases this with e|e <;> rw [e]
  have eq := balance sub hit (cap_of_no no)
  rw [sq] at eq
  have g : gap X ≤ 1 := by unfold gap; split <;> omega
  have : X.card = 3 ∨ X.card = 4 := by omega
  rcases this with h|h <;> rw [h] at eq <;> omega

/-- A selected line with three selected transversals has point-degree
sum six. If no pencil is complete the three degrees cannot all be odd. -/
theorem positive (sub : X ⊆ range 12) (cap : ∀ P ∈ nine, d X P ≤ 3)
    {i : Nat} (hi : i ∈ range 4) (occurs : 0 < s X i) (three : s X i + 3 = X.card) :
    0 < doubles X := by
  obtain ⟨x,hx⟩ := card_pos.mp occurs
  obtain ⟨sel,parallel⟩ := mem_inter.mp hx
  have loc := local_sum sub hi parallel
  rw [ite_eq_left sel] at loc
  by_contra none
  have h : (∑ P ∈ onLine x, d X P) = ∑ P ∈ onLine x, (2 * (d X P / 2) + 1) := by
    refine sum_congr rfl fun P hp => ?_
    obtain ⟨q,r⟩ := mem_filter.mp hp
    have a : 0 < d X P := card_pos.mpr ⟨x,mem_inter.mpr ⟨sel,r⟩⟩
    have b := cap P q
    have c : d X P ≠ 2 := fun e => none (card_pos.mpr ⟨P,mem_filter.mpr ⟨q,e⟩⟩)
    omega
  rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_ones, through x (sub sel)] at h
  omega

/-- With four or five lines and all four directions, every class contributes
one or two. At least one class has exactly three lines outside it. -/
theorem distribution (sub : X ⊆ range 12) (touch : ∀ i ∈ range 4, 0 < s X i)
    (size : X.card = 4 ∨ X.card = 5) :
    (∑ i ∈ range 4, s X i * s X i) + 8 = 3 * X.card ∧
    ∃ i ∈ range 4, s X i + 3 = X.card := by
  have le (i : Nat) (hi : i ∈ range 4) : s X i + 3 ≤ X.card := by
    have h : (∑ j ∈ range 4, ((if i = j then s X i else 0) + 1)) ≤
        ∑ j ∈ range 4, (s X j + if i = j then 1 else 0) := by
      refine sum_le_sum fun j hj => ?_
      have u := touch j hj
      by_cases e : i = j
      · subst j
        simp
      rw [ite_eq_right e,ite_eq_right e]
      omega
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hi, ← card_eq_sum_ones,
        card_range, dirs sub, sum_ite_eq, ite_eq_left hi] at h
    omega
  constructor
  · have h : (∑ i ∈ range 4, (s X i * s X i + 2)) = ∑ i ∈ range 4, 3 * s X i := by
      refine sum_congr rfl fun i hi => ?_
      have a := le i hi
      have b := touch i hi
      have e : s X i = 1 ∨ s X i = 2 := by omega
      rcases e with e|e <;> rw [e]
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_range, ← mul_sum, dirs sub] at h
    exact h
  · by_contra no
    have h : (∑ i ∈ range 4, (s X i + 4)) ≤ ∑ _i ∈ range 4, X.card := by
      refine sum_le_sum fun i hi => ?_
      have a := le i hi
      have b : s X i + 3 ≠ X.card := fun eq => no ⟨i,hi,eq⟩
      omega
    rw [sum_add_distrib, dirs sub, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, card_range] at h
    omega

/-- The same strict inequality excludes a pencil-free transversal in both
the four-line, eight-point case and the five-line, nine-point case. -/
theorem dense (sub : X ⊆ range 12) (hit : Hit X)
    (touch : ∀ i ∈ range 4, (X ∩ lines i).Nonempty)
    (size : X.card = 4 ∨ (X.card = 5 ∧ gap X = 0)) :
    ∃ P ∈ nine, P ⊆ X := by
  by_contra no
  have cover : ∀ i ∈ range 4, 0 < s X i := fun i hi => card_pos.mpr (touch i hi)
  obtain ⟨sq,i,hi,e⟩ := distribution sub cover (by omega)
  have eq := balance sub hit (cap_of_no no)
  have strict := positive sub (cap_of_no no) hi (cover i hi) e
  have g : gap X ≤ 1 := by unfold gap; split <;> omega
  rcases size with a|⟨a,_⟩ <;> rw [a] at eq <;> omega

theorem filled (h : (X ∩ ninth).Nonempty) : gap X = 0 := by
  have : 0 < d X ninth := card_pos.mpr h
  exact ite_eq_right (Nat.ne_of_gt this)

theorem triple (sub : X ⊆ range 12) (hit : Hit X) (size : X.card = 3) :
    ∃ i ∈ range 4, X = lines i := by
  by_contra bad
  have free : Free X := by
    intro i hi h
    have c := (show ∀ j ∈ range 4, (lines j).card = 3 by decide +kernel) i hi
    exact bad ⟨i,hi,(eq_of_subset_of_card_le h (by omega)).symm⟩
  obtain ⟨P,hp,has⟩ := sparse sub hit free (.inr size)
  have a := (point P hp).1
  have b := card_le_card has
  omega

theorem full (sub : X ⊆ range 12) (hit : Hit X) (size : X.card = 4)
    (free : Free X) (yes : (X ∩ ninth).Nonempty) : X ∈ nine := by
  obtain ⟨P,hp,has⟩ := sparse sub hit free (.inl (by rw [filled yes, size]))
  have eq := eq_of_subset_of_card_le has (size.trans (point P hp).1.symm).le
  exact eq ▸ hp

theorem miss (sub : X ⊆ range 12) (hit : Hit X) (size : X.card = 4)
    (no : ¬ (X ∩ ninth).Nonempty) :
    (∑ P ∈ eight, (X ∩ P).card) = 12 ∧ ∃ i ∈ range 4, ¬(X ∩ lines i).Nonempty := by
  constructor
  · have a := count_eight sub
    have b : ¬ 0 < d X ninth := fun h => no (card_pos.mp h)
    change (∑ P ∈ eight, d X P) = 12
    omega
  · by_contra bad
    have all4 : ∀ i ∈ range 4, (X ∩ lines i).Nonempty := by
      intro i hi
      by_contra hn
      exact bad ⟨i,hi,hn⟩
    obtain ⟨P,hp,has⟩ := dense sub hit all4 (.inl size)
    obtain ⟨x,hx⟩ := (point P hp).2
    exact no ⟨x,mem_inter.mpr ⟨has (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩

theorem five (sub : X ⊆ range 12) (hit : Hit X) (size : X.card = 5)
    (yes : (X ∩ ninth).Nonempty) (all4 : ∀ i ∈ range 4, (X ∩ lines i).Nonempty) :
    ∃ P ∈ nine, P ⊆ X :=
  dense sub hit all4 (.inr ⟨size,filled yes⟩)

end Incidence

theorem geometry : Geometry := by
  intro X sub hit
  exact ⟨Incidence.lower sub hit, Incidence.triple sub hit, Incidence.full sub hit,
    fun size _ no => Incidence.miss sub hit size no,
    Incidence.five sub hit⟩

end Capacity16.Pencil8
