import GCDefs

/-! Relate actual schedules to covers by sets of missed meetings.
Membership is tested on the original IDs. Only the integral rank uses an image. -/
namespace CriticalJoin
open Finset RealPrice Greedy Restrict
set_option autoImplicit false
universe u w

namespace Meeting
variable {α : Type u} {ι : Type w} [DecidableEq ι]
variable {P : Finset ι} {M : Finset α} {B : α → Finset ι} {t k : ℕ}

def missed (M : Finset α) (B : α → Finset ι) (i : ι) : Finset α :=
  M.filter (fun a => i ∉ B a)

theorem count [DecidableEq α] {a : α} (ha : a ∈ M)
    (seats : ∀ b ∈ M, B b ⊆ P ∧ (B b).card = k) :
    (P.filter (fun i => a ∈ missed M B i)).card = P.card - k := by
  have eq : P.filter (fun i => a ∈ missed M B i) = P \ B a := by
    ext i
    simp only [missed, mem_filter, mem_sdiff, ha, true_and]
  rw [eq, card_sdiff_of_subset (seats a ha).1, (seats a ha).2]

theorem unit_load [DecidableEq α] (hk : k < P.card)
    (seats : ∀ a ∈ M, B a ⊆ P ∧ (B a).card = k) :
    ExactLoad P (missed M B) M (fun _ => 1 / ((P.card - k : ℕ) : ℝ)) := by
  intro a ha
  have pos : (0 : ℝ) < ((P.card - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hk
  rw [← sum_filter, sum_const, nsmul_eq_mul, count ha seats, ← mul_div_assoc,
    mul_one, div_self pos.ne']

/-- With at least one absentee per meeting, a minimum cover can be
represented by distinct people. This also holds when M is empty. -/
theorem iff_rank [DecidableEq α] (ht : t ≤ P.card)
    (away : ∀ a ∈ M, ∃ i ∈ P, i ∉ B a) :
    (∀ T ⊆ P, T.card = t → ∃ a ∈ M, T ⊆ B a) ↔
      t + 1 ≤ rank P (missed M B) M := by
  constructor
  · intro all_t
    have cv : ∀ a ∈ M, ∃ i ∈ P, a ∈ missed M B i := by
      intro a ha
      obtain ⟨i,hi,absent⟩ := away a ha
      exact ⟨i,hi,mem_filter.mpr ⟨ha,absent⟩⟩
    obtain ⟨J,sub,cj,hit⟩ := choose_ids cv
    have jp : J ⊆ P := Subset.trans sub (filter_subset _ _)
    change J.card = rank P (missed M B) M at cj
    rw [← cj]
    by_contra h
    obtain ⟨T,jt,tp,ct⟩ := exists_subsuperset_card_eq jp (show J.card ≤ t by omega) ht
    obtain ⟨a,ha,present⟩ := all_t T tp ct
    obtain ⟨i,hi,absent⟩ := hit a ha
    exact (mem_filter.mp absent).2 (present (jt hi))
  · intro need T sub ct
    by_contra no
    have hit : ∀ a ∈ M, ∃ i ∈ T, a ∈ missed M B i := by
      intro a ha
      by_contra none
      apply no
      refine ⟨a,ha,?_⟩
      intro i hi
      by_contra absent
      exact none ⟨i,hi,mem_filter.mpr ⟨ha,absent⟩⟩
    have le : rank P (missed M B) M ≤ T.card := id_bound sub hit
    omega

private theorem pay {n r s v m : ℕ} (pos : 0 < s) (atleast : n ≤ r)
    (bill : 21 * (r : ℝ) ≤ 20 * ((v : ℝ) * (1 / (s : ℝ))) + 4 * (m : ℝ)) :
    21 * s * n ≤ 20 * v + 4 * m * s := by
  have hs : (0 : ℝ) < s := by exact_mod_cast pos
  have hr : (n : ℝ) ≤ r := by exact_mod_cast atleast
  have h : (21 : ℝ) * s * n ≤ 20 * v + 4 * m * s := by
    calc
      (21 : ℝ) * s * n = 21 * n * s := by ring
      _ ≤ 21 * (r : ℝ) * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) hs.le
      _ ≤ (20 * ((v : ℝ) * (1 / (s : ℝ))) + 4 * (m : ℝ)) * s :=
        mul_le_mul_of_nonneg_right bill hs.le
      _ = _ := by
        rw [add_mul, mul_assoc (20 : ℝ) _ (s : ℝ), mul_assoc (v : ℝ) _ (s : ℝ),
          div_mul_cancel₀ _ hs.ne', mul_one]
  exact_mod_cast h

end Meeting

namespace Greedy
theorem meeting21 {α : Type u} {ι : Type w} [DecidableEq α]
    (exact_bound : ∀ {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ},
      (∀ i ∈ I, 0 ≤ x i) → ExactLoad I F W x →
      21 * (rank I F W : ℝ) ≤ 20 * mass I x + 4 * (W.card : ℝ))
    (P : Finset ι) (M : Finset α) (B : α → Finset ι)
    {t k : ℕ} (_ht : 1 ≤ t) (htk : t ≤ k) (hk : k < P.card)
    (seats : ∀ a ∈ M, B a ⊆ P ∧ (B a).card = k)
    (all_t : ∀ T ⊆ P, T.card = t → ∃ a ∈ M, T ⊆ B a) :
    21 * (P.card - k) * (t + 1) ≤ 20 * P.card + 4 * M.card * (P.card - k) := by
  classical
  let s := P.card - k
  have pos : 0 < s := Nat.sub_pos_of_lt hk
  have away : ∀ a ∈ M, ∃ i ∈ P, i ∉ B a := by
    intro a ha
    have ne : (P.filter (fun i => a ∈ Meeting.missed M B i)).Nonempty :=
      card_pos.mp (by rw [Meeting.count ha seats]; exact pos)
    obtain ⟨i,hi⟩ := ne
    obtain ⟨ip,ia⟩ := mem_filter.mp hi
    exact ⟨i,ip,(mem_filter.mp ia).2⟩
  have need := (Meeting.iff_rank (htk.trans hk.le) away).mp all_t
  have loads := Meeting.unit_load hk seats
  have nn : ∀ _i ∈ P, 0 ≤ 1 / (s : ℝ) :=
    fun _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have bill := exact_bound nn loads
  change 21 * (rank P (Meeting.missed M B) M : ℝ) ≤
    20 * (∑ _i ∈ P, 1 / (s : ℝ)) + 4 * (M.card : ℝ) at bill
  rw [sum_const, nsmul_eq_mul] at bill
  exact Meeting.pay pos need bill

/-- Exterior names may be present in the lists. Count only people in P. -/
theorem meeting21_on {α : Type u} {ι : Type w} [DecidableEq α] [DecidableEq ι]
    (exact_bound : ∀ {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ},
      (∀ i ∈ I, 0 ≤ x i) → ExactLoad I F W x →
      21 * (rank I F W : ℝ) ≤ 20 * mass I x + 4 * (W.card : ℝ))
    (P : Finset ι) (M : Finset α) (B : α → Finset ι)
    {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hk : k < P.card)
    (seats : ∀ a ∈ M, (B a ∩ P).card = k)
    (all_t : ∀ T ⊆ P, T.card = t → ∃ a ∈ M, T ⊆ B a) :
    21 * (P.card - k) * (t + 1) ≤ 20 * P.card + 4 * M.card * (P.card - k) := by
  apply meeting21 exact_bound P M (fun a => B a ∩ P) ht htk hk
  · exact fun a ha => ⟨inter_subset_right,seats a ha⟩
  · intro T hp ct
    obtain ⟨a,ha,sub⟩ := all_t T hp ct
    exact ⟨a,ha,fun _ hi => mem_inter.mpr ⟨sub hi,hp hi⟩⟩

end Greedy
end CriticalJoin
