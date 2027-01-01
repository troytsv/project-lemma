import AllWidths

/-!
From an actual packing to a design on the same labels.
All counts are on finite families. We never search among possible extensions.
-/

namespace SimpleLeave

open Finset

universe u

variable {α : Type u} [DecidableEq α]

def uncovered (V : Finset α) (t : ℕ) (P : Family α) : Family α :=
  (V.powersetCard t).filter (fun T => load P T = 0)

/-- In particular, every member of P occurs in D with the same labels. -/
abbrev Retains (V : Finset α) (t k : ℕ) (P D : Family α) : Prop :=
  P ⊆ D ∧ D ⊆ V.powersetCard k ∧ ∀ T ∈ V.powersetCard t, load D T = 1

variable {V I T : Finset α} {t k m : ℕ} {P C D : Family α}

/-- A packing can be checked on pairs of supplied blocks. -/
theorem packing_by_overlap (V : Finset α)
    (meet : ∀ B ∈ P, ∀ R ∈ P, B ≠ R → (B ∩ R).card < t) :
    ∀ T ∈ V.powersetCard t, load P T ≤ 1 := by
  intro T hT
  unfold load
  apply card_le_one.mpr
  intro B hB R hR
  obtain ⟨hb, hTB⟩ := mem_filter.mp hB
  obtain ⟨hr, hTR⟩ := mem_filter.mp hR
  by_contra h
  have le := card_le_card (subset_inter hTB hTR)
  rw [(mem_powersetCard.mp hT).2] at le
  exact (meet B hb R hr h).not_ge le

private theorem restricted_load (P : Family α) (h : I ⊆ T) :
    load (P.filter (fun B => I ⊆ B)) T = load P T := by
  unfold load
  apply congrArg Finset.card
  apply Finset.ext
  intro B
  simp only [mem_filter]
  exact ⟨fun g => ⟨g.1.1, g.2⟩, fun g => ⟨⟨g.1, h.trans g.2⟩, g.2⟩⟩

/-- Count the old incidences through I by applying the anchored count to
only the old blocks containing I. No packing assumption here. -/
theorem old_incidence (width : P ⊆ V.powersetCard k) (ht : t ≤ k)
    (hi : I.card ≤ t) :
    (∑ T ∈ (V.powersetCard t).filter (fun T => I ⊆ T), load P T) =
      load P I * (k - I.card).choose (t - I.card) := by
  let R := P.filter (fun B => I ⊆ B)
  have fit : R ⊆ faces V I (k - I.card) := by
    intro B hB
    obtain ⟨hb, hIB⟩ := mem_filter.mp hB
    obtain ⟨hBV, hc⟩ := mem_powersetCard.mp (width hb)
    exact mem_faces.mpr ⟨hBV, hIB, by omega⟩
  have s := count_rows fit (t - I.card)
  have e : faces V I (t - I.card) =
      (V.powersetCard t).filter (fun T => I ⊆ T) := by
    unfold faces
    rw [show I.card + (t - I.card) = t by omega]
  rw [e] at s
  refine Eq.trans ?_ s
  refine sum_congr rfl ?_
  intro T hT
  exact (restricted_load P (mem_filter.mp hT).2).symm

/-- Exact subtraction, valid also for the empty test set. -/
theorem residual_identity (width : P ⊆ V.powersetCard k)
    (pack : ∀ T ∈ V.powersetCard t, load P T ≤ 1) (ht : t ≤ k)
    (hI : I ⊆ V) (hi : I.card ≤ t) :
    load (uncovered V t P) I + load P I * (k - I.card).choose (t - I.card) =
      (V.card - I.card).choose (t - I.card) := by
  let Q := (V.powersetCard t).filter (fun T => I ⊆ T)
  have holes : load (uncovered V t P) I =
      ∑ T ∈ Q, if load P T = 0 then (1 : ℕ) else 0 := by
    rw [← sum_filter, ← card_eq_sum_ones]
    change (((V.powersetCard t).filter (fun T => load P T = 0)).filter
      (fun T => I ⊆ T)).card = (Q.filter (fun T => load P T = 0)).card
    unfold Q
    rw [filter_comm]
  calc
    _ = (∑ T ∈ Q, if load P T = 0 then 1 else 0) + ∑ T ∈ Q, load P T := by
      rw [holes, ← old_incidence width ht hi]
    _ = ∑ _ ∈ Q, 1 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro T hT
      have cap := pack T (mem_filter.mp hT).1
      by_cases z : load P T = 0
      · rw [ite_eq_left z, z, Nat.add_zero]
      · rw [ite_eq_right z, Nat.zero_add]
        omega
    _ = Q.card := (card_eq_sum_ones Q).symm
    _ = _ := card_filter_powersetCard_subset I V t hI hi

private theorem load_nil (P : Family α) : load P ∅ = P.card := by
  simp [load]

theorem uncovered_size (width : P ⊆ V.powersetCard k)
    (pack : ∀ T ∈ V.powersetCard t, load P T ≤ 1) (ht : t ≤ k)
    (short : (P.card + m) * k.choose t = V.card.choose t) :
    (uncovered V t P).card = m * k.choose t := by
  have s := residual_identity width pack ht (empty_subset V) (by simp)
  simp only [load_nil, card_empty, Nat.sub_zero] at s
  rw [Nat.add_mul] at short
  omega

theorem uncovered_divisor (width : P ⊆ V.powersetCard k)
    (pack : ∀ T ∈ V.powersetCard t, load P T ≤ 1) (ht : t ≤ k)
    (hI : I ⊆ V) (hi : I.card ≤ t)
    (divisor : (k - I.card).choose (t - I.card) ∣ (V.card - I.card).choose (t - I.card)) :
    (k - I.card).choose (t - I.card) ∣ load (uncovered V t P) I := by
  rw [← residual_identity width pack ht hI hi] at divisor
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left _ (load P I))).mpr divisor

/-- Two disjoint block families have additive row counts. -/
theorem load_disjoint_union (dis : Disjoint C P) (T : Finset α) :
    load (C ∪ P) T = load C T + load P T := by
  have h : Disjoint (C.filter (fun B => T ⊆ B)) (P.filter (fun B => T ⊆ B)) := by
    apply disjoint_left.mpr
    intro B hc hp
    exact disjoint_left.mp dis (mem_filter.mp hc).1 (mem_filter.mp hp).1
  unfold load
  rw [filter_union, card_union_of_disjoint h]

theorem Retains.balance (r : Retains V t k P D) (hT : T ∈ V.powersetCard t) :
    load (D \ P) T + load P T = 1 := by
  have dis : Disjoint (D \ P) P := sdiff_disjoint
  rw [← load_disjoint_union dis, sdiff_union_of_subset r.1]
  exact r.2.2 T hT

/-- Every extension forces each ordinary order divisor on existing sets. -/
theorem Retains.link_count (r : Retains V t k P D) (ht : t ≤ k)
    (hI : I ⊆ V) (hi : I.card ≤ t) :
    load D I * (k - I.card).choose (t - I.card) =
      (V.card - I.card).choose (t - I.card) := by
  let Q := (V.powersetCard t).filter (fun T => I ⊆ T)
  calc
    _ = ∑ T ∈ Q, load D T := (old_incidence r.2.1 ht hi).symm
    _ = ∑ _ ∈ Q, 1 := sum_congr rfl (fun T hT => r.2.2 T (mem_filter.mp hT).1)
    _ = Q.card := (card_eq_sum_ones Q).symm
    _ = _ := card_filter_powersetCard_subset I V t hI hi

/-- Volume is a consequence of exact row counts. -/
theorem Retains.volume (r : Retains V t k P D) (ht : t ≤ k) :
    D.card * k.choose t = V.card.choose t := by
  simpa only [load_nil, card_empty, Nat.sub_zero] using
    Retains.link_count r ht (empty_subset V) (by simp)

/-- This applies to every design containing the input. The number of
new blocks does not occur in the predicate defining competing designs. -/
theorem Retains.fresh_size (r : Retains V t k P D) (ht : t ≤ k)
    (short : (P.card + m) * k.choose t = V.card.choose t) :
    (D \ P).card = m := by
  have size := Nat.eq_of_mul_eq_mul_right (Nat.choose_pos ht)
    ((Retains.volume r ht).trans short.symm)
  rw [card_sdiff_of_subset r.1, size, Nat.add_sub_cancel_left]

/-- A common block would charge each of its rows twice against capacity one. -/
theorem separate_blocks (ht : t ≤ k) (width : P ⊆ V.powersetCard k)
    (balance : ∀ T ∈ V.powersetCard t, load C T + load P T = 1) :
    Disjoint C P := by
  apply disjoint_left.mpr
  intro B hc hp
  obtain ⟨hb, size⟩ := mem_powersetCard.mp (width hp)
  obtain ⟨T, hTB, htc⟩ := exists_subset_card_eq (show t ≤ B.card by omega)
  have one := balance T (mem_powersetCard.mpr ⟨hTB.trans hb, htc⟩)
  have u : 0 < load C T := load_pos.mpr ⟨B, hc, hTB⟩
  have v : 0 < load P T := load_pos.mpr ⟨B, hp, hTB⟩
  omega

/-- The equality of total capacities supplies rank zero. For the other
ranks it suffices to test the order through m. -/
theorem extend_through (ht : t < k) (hm : m < t) (width : P ⊆ V.powersetCard k)
    (pack : ∀ T ∈ V.powersetCard t, load P T ≤ 1)
    (short : (P.card + m) * k.choose t = V.card.choose t)
    (adm : ∀ i : ℕ, 1 ≤ i → i ≤ m → (k - i).choose (t - i) ∣
      (V.card - i).choose (t - i)) :
    ∃! D : Family α, Retains V t k P D := by
  let E := uncovered V t P
  have rows : ∀ T ∈ E, T ⊆ V ∧ T.card = t := by
    intro T hT
    exact mem_powersetCard.mp (mem_filter.mp hT).1
  have test : ∀ I : Finset α, I ⊆ V → 1 ≤ I.card → I.card ≤ m →
      (k - I.card).choose (t - I.card) ∣ load E I := by
    intro I hI hi hi'
    exact uncovered_divisor width pack ht.le hI (by omega) (adm _ hi hi')
  obtain ⟨C, ⟨_, valid, hit⟩, unq⟩ := all_widths V t k m E ht hm rows
    (uncovered_size width pack ht.le short) test
  have balance : ∀ T ∈ V.powersetCard t, load C T + load P T = 1 := by
    intro T hT
    obtain ⟨hTV, htT⟩ := mem_powersetCard.mp hT
    have s : load C T = if T ∈ E then 1 else 0 := hit T hTV htT
    have old := pack T hT
    rw [s]
    simp only [E, uncovered, mem_filter, hT, true_and]
    split <;> omega
  have dis := separate_blocks ht.le width balance
  refine ⟨C ∪ P, ⟨subset_union_right, union_subset ?_ width, ?_⟩, ?_⟩
  · intro B hb
    exact mem_powersetCard.mpr (valid B hb)
  · intro T hT
    rw [load_disjoint_union dis]
    exact balance T hT
  · intro D r
    have recovers : D \ P = C := by
      apply unq
      refine ⟨Retains.fresh_size r ht.le short, ?_, ?_⟩
      · intro B hB
        exact mem_powersetCard.mp (r.2.1 (mem_sdiff.mp hB).1)
      · intro T hTV htT
        have hT : T ∈ V.powersetCard t := mem_powersetCard.mpr ⟨hTV, htT⟩
        have s := Retains.balance r hT
        change load (D \ P) T = if T ∈ E then 1 else 0
        simp only [E, uncovered, mem_filter, hT, true_and]
        split <;> omega
    rw [← recovers, sdiff_union_of_subset r.1]

/-- Original index-one packing, ordinary admissibility, and literal old
block retention. Uniqueness ranges over all extensions on V. -/
theorem steiner_extension (V : Finset α) (t k m : ℕ) (P : Finset (Finset α))
    (ht : t < k) (hm : m < t)
    (admissible : ∀ i : ℕ, i < t →
      (k - i).choose (t - i) ∣ (V.card - i).choose (t - i))
    (width : P ⊆ V.powersetCard k)
    (packing : ∀ T ∈ V.powersetCard t, (P.filter (fun B => T ⊆ B)).card ≤ 1)
    (missing : P.card + m = V.card.choose t / k.choose t) :
    (∃! D : Finset (Finset α), P ⊆ D ∧ D ⊆ V.powersetCard k ∧
      ∀ T ∈ V.powersetCard t, (D.filter (fun B => T ⊆ B)).card = 1) ∧
    (∀ D : Family α, Retains V t k P D → (D \ P).card = m) := by
  have div : k.choose t ∣ V.card.choose t := by
    simpa using admissible 0 (by omega)
  have short : (P.card + m) * k.choose t = V.card.choose t := by
    rw [missing]
    exact Nat.div_mul_cancel div
  have checks : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      (k - i).choose (t - i) ∣ (V.card - i).choose (t - i) :=
    fun i _ hi => admissible i (hi.trans_lt hm)
  exact ⟨extend_through ht hm width packing short checks,
    fun _ r => Retains.fresh_size r ht.le short⟩

end SimpleLeave
