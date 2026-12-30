import Original21
import LineScalar

/-!
A schedule keeps the original people and the original meeting IDs.
The link at a person filters IDs and removes that person from each list.
-/
namespace CriticalJoin.Links
open Finset Greedy Restrict RealPrice
set_option autoImplicit false
universe u w

/-- One line of the rank bound at the two given types. -/
def ExactLine (α : Type u) (ι : Type w) (r : ℕ) : Prop :=
  ∀ [DecidableEq α] {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ},
    (∀ i ∈ I, 0 ≤ x i) → ExactLoad I F W x →
    (rank I F W : ℝ) ≤ Lines.a r * mass I x + Lines.b r * (W.card : ℝ)

/-- Original21 discharges the initial line with no additional premise. -/
theorem initial (α : Type u) (ι : Type w) : ExactLine α ι 4 := by
  intro _ I F W x nn loads
  have h := rank21 nn (show ∀ a ∈ W, 1 ≤ ∑ i ∈ I, if a ∈ F i then x i else 0 from
    fun a ha => (loads a ha).ge)
  rw [Lines.a_four, Lines.b_four]
  linarith only [h]

/-- A lower bound on actual schedules, including repeated meeting lists. -/
def Lower (α : Type u) (ι : Type w) (v k t z : ℕ) : Prop :=
  ∀ (P : Finset ι) (M : Finset α) (B : α → Finset ι), P.card = v →
    (∀ q ∈ M, B q ⊆ P ∧ (B q).card = k) →
    (∀ T ⊆ P, T.card = t → ∃ q ∈ M, T ⊆ B q) → z ≤ M.card

variable {α : Type u} {ι : Type w} {v k t z r : ℕ}

/-- The meeting application uses this single index of the exact-load bound. -/
theorem schedule_line (_hr : 4 ≤ r) (exact_line : ExactLine α ι r)
    (P : Finset ι) (M : Finset α) (B : α → Finset ι)
    (_ht : 1 ≤ t) (htk : t ≤ k) (hk : k < P.card)
    (seats : ∀ q ∈ M, B q ⊆ P ∧ (B q).card = k)
    (all_t : ∀ T ⊆ P, T.card = t → ∃ q ∈ M, T ⊆ B q) :
    ((t : ℝ) + 1) * ((P.card : ℝ) - k) ≤
      Lines.a r * P.card + Lines.b r * M.card * ((P.card : ℝ) - k) := by
  classical
  let s : ℝ := ((P.card - k : ℕ) : ℝ)
  have hs : 0 < s := by
    unfold s
    exact_mod_cast Nat.sub_pos_of_lt hk
  have away : ∀ q ∈ M, ∃ i ∈ P, i ∉ B q := by
    intro q hq
    by_contra h
    have sub : P ⊆ B q := fun i hi => by
      by_contra hn
      exact h ⟨i,hi,hn⟩
    exact hk.not_ge ((card_le_card sub).trans_eq (seats q hq).2)
  have need := (Meeting.iff_rank (htk.trans hk.le) away).mp all_t
  have lower : (t : ℝ) + 1 ≤ (rank P (Meeting.missed M B) M : ℝ) := by
    exact_mod_cast need
  have loads := Meeting.unit_load hk seats
  have nn : ∀ _i ∈ P, 0 ≤ 1 / s := fun _ _ => div_nonneg zero_le_one hs.le
  have bill := lower.trans (exact_line nn loads)
  change (t : ℝ) + 1 ≤ Lines.a r * (∑ _i ∈ P, 1 / s) + Lines.b r * M.card at bill
  rw [sum_const, nsmul_eq_mul] at bill
  rw [← Nat.cast_sub hk.le]
  have pay := mul_le_mul_of_nonneg_right bill hs.le
  rw [add_mul (Lines.a r * _) _ s, mul_assoc (Lines.a r) _ s, mul_assoc (P.card : ℝ) _ s,
      div_mul_cancel₀ _ hs.ne', mul_one] at pay
  exact pay

/-- A strength-zero cover contains a meeting for the empty group. -/
theorem zero_lower (α : Type u) (ι : Type w) (v k : ℕ) : Lower α ι v k 0 1 := by
  intro P M B _ _ covers
  obtain ⟨q,hq,_⟩ := covers ∅ (empty_subset P) rfl
  exact card_pos.mpr ⟨q,hq⟩

/-- The integer ceiling of v z / k for k positive. -/
def roundUp (v k z : ℕ) : ℕ := (v * z + k - 1) / k

theorem roundUp_le (hk : 0 < k) (m : ℕ) : roundUp v k z ≤ m ↔ v*z ≤ k*m := by
  rw [roundUp, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul, Nat.mul_comm m k]
  omega

/-- Count incidences through every person. No image is taken on lists. -/
theorem point_count (P : Finset ι) (M : Finset α) (B : α → Finset ι)
    (ht : 1 ≤ t)
    (seats : ∀ q ∈ M, B q ⊆ P ∧ (B q).card = k)
    (all_t : ∀ T ⊆ P, T.card = t → ∃ q ∈ M, T ⊆ B q)
    (prior : Lower α ι (P.card-1) (k-1) (t-1) z) :
    P.card * z ≤ k * M.card := by
  classical
  let through := fun i => M.filter fun q => i ∈ B q
  have links : ∀ i ∈ P, z ≤ (through i).card := by
    intro i hi
    refine prior (P.erase i) (through i) (fun q => (B q).erase i) (card_erase_of_mem hi) ?_ ?_
    · intro q hq
      obtain ⟨qm,iq⟩ := mem_filter.mp hq
      refine ⟨fun p hp => ?_, ?_⟩
      · exact mem_erase.mpr ⟨(mem_erase.mp hp).1,(seats q qm).1 (mem_erase.mp hp).2⟩
      · rw [card_erase_of_mem iq, (seats q qm).2]
    · intro T sub ct
      have miss : i ∉ T := fun h => (mem_erase.mp (sub h)).1 rfl
      have sub' : insert i T ⊆ P := insert_subset hi (sub.trans (erase_subset i P))
      have card' : (insert i T).card = t := by rw [card_insert_of_notMem miss, ct]; omega
      obtain ⟨q,qm,part⟩ := all_t _ sub' card'
      refine ⟨q,mem_filter.mpr ⟨qm,part (mem_insert_self _ _)⟩,fun p hp => ?_⟩
      exact mem_erase.mpr ⟨(mem_erase.mp (sub hp)).1,part (mem_insert_of_mem hp)⟩
  calc
    P.card * z = ∑ _i ∈ P, z := by simp
    _ ≤ ∑ i ∈ P, (through i).card := sum_le_sum links
    _ = ∑ i ∈ P, ∑ q ∈ M, if i ∈ B q then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [through]
    _ = ∑ q ∈ M, ∑ i ∈ P, if i ∈ B q then (1 : ℕ) else 0 := sum_comm
    _ = ∑ _q ∈ M, k := by
      apply sum_congr rfl
      intro q hq
      have same : P.filter (fun i => i ∈ B q) = B q := by
        ext i
        rw [mem_filter]
        exact ⟨And.right, fun hi => ⟨(seats q hq).1 hi,hi⟩⟩
      rw [← sum_filter, same]
      simp [(seats q hq).2]
    _ = k * M.card := by simp [Nat.mul_comm]

theorem point (ht : 1 ≤ t) (htk : t ≤ k)
    (prior : Lower α ι (v-1) (k-1) (t-1) z) :
    Lower α ι v k t (roundUp v k z) := by
  intro P M B size seats all_t
  subst v
  exact (roundUp_le (ht.trans htk) _).mpr (point_count P M B ht seats all_t prior)

/-- Increase v, k and t together, rounding separately after each link. -/
def rise (v k z d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) z
    (fun i x => roundUp (v+i+1) (k+i+1) x) d

theorem iterate (htk : t ≤ k) (base : Lower α ι v k t z) (d : ℕ) :
    Lower α ι (v+d) (k+d) (t+d) (rise v k z d) := by
  induction d with
  | zero => exact base
  | succ i ih =>
    change Lower α ι (v+i+1) (k+i+1) (t+i+1) (roundUp (v+i+1) (k+i+1) (rise v k z i))
    apply point (by omega) (by omega)
    simpa only [Nat.add_sub_cancel] using ih

end CriticalJoin.Links
