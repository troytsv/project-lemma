module

public import Lemma040.TetraOmit

@[expose] public section

namespace Capacity16.Tetra
open Finset Weighted
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- g per label outside D, one at the opposite midpoint, and |M| per tag
discounted by one on each tag in M. -/
def rate (D M : Row) (g i : Nat) : Nat :=
  (g*1 + (if mid D = i then 1 else 0) + M.card * inside i tags) -
    (g * inside i D + inside i M)

theorem rate_line (D M : Row) (marked : M ⊆ tags) (g i : Nat) :
    rate D M g i + g * inside i D + inside i M =
      g*1 + (if mid D = i then 1 else 0) + M.card * inside i tags := by
  have a : g * inside i D ≤ g := by
    unfold inside
    split <;> simp
  have b : inside i M ≤ M.card * inside i tags := by
    by_cases hi : i ∈ M
    · have pos : 0 < M.card := card_pos.mpr ⟨i,hi⟩
      rw [inside, ite_eq_left hi, inside, ite_eq_left (marked hi), Nat.mul_one]
      exact pos
    · rw [inside,ite_eq_right hi]
      exact Nat.zero_le _
  rw [rate, Nat.add_assoc, Nat.sub_add_cancel]
  omega

theorem tally (D M : Row) (marked : M ⊆ tags) (g : Nat) (S : Row) :
    (∑ i ∈ S, rate D M g i) + g * cnt S D + cnt S M =
      g*S.card + inside (mid D) S + M.card * cnt S tags := by
  have e : (∑ i ∈ S, (rate D M g i + g * inside i D + inside i M)) =
      ∑ i ∈ S, (g*1 + (if mid D = i then 1 else 0) + M.card * inside i tags) :=
    sum_congr rfl fun i _ => rate_line D M marked g i
  simpa only [sum_add_distrib, ← mul_sum, count_sum, bit_sum, ← card_eq_sum_ones] using e

theorem budget {D M : Row} (d : D ∈ diags) (marked : M ⊆ tags) (g : Nat) :
    (∑ i ∈ range 16, rate D M g i) = 12*g + 1 + 2*M.card := by
  have tag : tags ⊆ range 16 := by decide +kernel
  have size : tags.card = 3 := by decide +kernel
  obtain ⟨sub,card,m⟩ :=
    (show ∀ F ∈ diags, F ⊆ range 16 ∧ F.card = 4 ∧ mid F ∈ range 16 by decide +kernel) D d
  have e := tally D M marked g (range 16)
  have hM : M ⊆ range 16 := marked.trans tag
  simp only [cnt,inter_eq_right.mpr sub,inter_eq_right.mpr tag, inter_eq_right.mpr hM,
    card,card_range,size,inside,ite_eq_left m] at e
  omega


theorem rate_paid {A : Family} {w : Row → Nat} {D : Row} {g : Nat}
    (h : Weighted 24 82 A w) (eq : fours A = seven)
    (tight : ∀ S ∈ A, 5 ≤ S.card → cost S = 28) (d : D ∈ diags)
    (sel : g = if (omitted A D).card = 0 then 4 else 2)
    (S : Row) (s : S ∈ A) :
    4*g+(omitted A D).card+(if S ∈ diags then 1 else 0) ≤
      (∑ i ∈ S, rate D (omitted A D) g i) +
      (if S.card = 4 then g+(omitted A D).card else 0) +
      (if S = D then 3*g+1 else 0) := by
  have e := tally D (omitted A D) (in_tags A D) g S
  by_cases four : S.card = 4
  · have fs : S ∈ seven := by
      rw [← eq]
      exact mem_filter.mpr ⟨s,four⟩
    obtain ⟨t,dc,mm⟩ := small_table D d S fs
    have zero : cnt S (omitted A D) = 0 :=
      Nat.eq_zero_of_le_zero ((below S (in_tags A D)).trans t.le)
    rw [zero,four,t,dc,mm,Nat.mul_zero] at e
    rw [ite_eq_left four]
    by_cases same : S = D
    · have sd : S ∈ diags := same.symm ▸ d
      simp only [ite_eq_left same,ite_eq_left sd] at e ⊢
      omega
    · rw [ite_eq_right same] at e ⊢
      by_cases sd : S ∈ diags
      · simp only [ite_eq_left sd,ite_eq_right same] at e ⊢
        omega
      · simp only [ite_eq_right sd] at e ⊢
        omega
  · have large : 5 ≤ S.card := by
      have := h.min_four (by decide) (by decide) s
      omega
    have nd : S ∉ diags := by
      intro sd
      exact four (of_four eq (by rw [split7]; exact mem_union_right _ sd)).2
    have diff : S ≠ D := fun same => nd (same.symm ▸ d)
    have hit := hit_all h eq s
    have sub := h.sub S s
    have n := (exact_counts sub hit large (tight S s large)).1
    have f := classify sub hit d large (tight S s large)
    have localBound := large_charge h s n f sel
    rw [ite_eq_right nd,ite_eq_right four,ite_eq_right diff]
    omega

end Capacity16.Tetra
