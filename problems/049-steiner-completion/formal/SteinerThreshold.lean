import SteinerBridge
import PairGlobal
import PairPath

/-!
Index-one packings at the first deficit not covered by steiner_extension.
The guard uses just the old blocks incident with I. The pair test on
V \ I represents both cliques by their full k-sets, with I attached.
-/

namespace SimpleLeave

open Finset

universe u

variable {α : Type u} [DecidableEq α]

abbrev PairRepairs (V : Finset α) (t k : ℕ) (P : Family α) : Prop :=
  ∀ I : Finset α, I ⊆ V → I.card = t - 2 →
    (load P I + 2) * (k - I.card).choose 2 = (V.card - I.card).choose 2 →
    ∃ F : Family α, F.card = 2 ∧ (∀ B ∈ F, B ⊆ V ∧ I ⊆ B ∧ B.card = k) ∧
      ∀ J : Finset α, J ⊆ V \ I → J.card = 2 →
        load F J = if load P (I ∪ J) = 0 then 1 else 0

variable {V I J : Finset α} {k t : ℕ} {P C D : Family α}

namespace Threshold

/-- No division is needed to recognize a link with exactly two missing blocks. -/
theorem trigger (ht : 2 ≤ t) (hk : t ≤ k) (width : P ⊆ V.powersetCard k)
    (pack : ∀ T ∈ V.powersetCard t, load P T ≤ 1)
    (hi : I ⊆ V) (ci : I.card = t - 2) :
    load (uncovered V t P) I = 2 * (k - (t - 2)).choose 2 ↔
    (load P I + 2) * (k - I.card).choose 2 = (V.card - I.card).choose 2 := by
  have h := residual_identity width pack hk hi (by omega)
  rw [show t - I.card = 2 by omega, ci] at h
  rw [ci, Nat.add_mul]
  omega

/-- On a genuine pair outside I, a missing row is exactly an unused pair. -/
theorem edge (P : Family α) (ht : 2 ≤ t) (hi : I ⊆ V) (ci : I.card = t - 2)
    (hj : J ⊆ V \ I) (cj : J.card = 2) :
    (if I ∪ J ∈ uncovered V t P then 1 else 0 : ℕ) =
      (if load P (I ∪ J) = 0 then 1 else 0) := by
  have hv : J ⊆ V := fun _ h => (mem_sdiff.mp (hj h)).1
  have dis : Disjoint I J := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (hj h')).2 h)
  have row : I ∪ J ∈ V.powersetCard t := by
    refine mem_powersetCard.mpr ⟨union_subset hi hv, ?_⟩
    rw [card_union_of_disjoint dis]
    omega
  simp only [uncovered, mem_filter, row, true_and]

private abbrev Fresh (V : Finset α) (t k : ℕ) (P C : Family α) : Prop :=
  C.card = t ∧ (∀ B ∈ C, B ⊆ V ∧ B.card = k) ∧
  ∀ T : Finset α, T ⊆ V → T.card = t →
    (C.filter (fun B => T ⊆ B)).card = if T ∈ uncovered V t P then 1 else 0

private theorem extract (hk : t ≤ k) (short : (P.card + t) * k.choose t = V.card.choose t)
    (r : Retains V t k P D) : Fresh V t k P (D \ P) := by
  refine ⟨Retains.fresh_size r hk short, ?_, ?_⟩
  · intro B hB
    exact mem_powersetCard.mp (r.2.1 (mem_sdiff.mp hB).1)
  · intro T sub size
    have row : T ∈ V.powersetCard t := mem_powersetCard.mpr ⟨sub, size⟩
    have balance := Retains.balance r row
    change load (D \ P) T = if T ∈ uncovered V t P then 1 else 0
    simp only [uncovered, mem_filter, row, true_and]
    split <;> omega

private theorem restore (hk : t ≤ k) (width : P ⊆ V.powersetCard k)
    (pack : ∀ T ∈ V.powersetCard t, load P T ≤ 1)
    (fresh : Fresh V t k P C) : Retains V t k P (C ∪ P) := by
  have balance : ∀ T ∈ V.powersetCard t, load C T + load P T = 1 := by
    intro T hT
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hT
    have count : load C T = if T ∈ uncovered V t P then 1 else 0 := fresh.2.2 T sub size
    have old := pack T hT
    rw [count]
    simp only [uncovered, mem_filter, hT, true_and]
    split <;> omega
  have dis := separate_blocks hk width balance
  refine ⟨subset_union_right, union_subset ?_ width, ?_⟩
  · intro B hB
    exact mem_powersetCard.mpr (fresh.2.1 B hB)
  · intro T hT
    rw [load_disjoint_union dis]
    exact balance T hT

private theorem fresh_unique (hk : t ≤ k) (a : Fresh V t k P C)
    (b : Fresh V t k P D) : C = D := by
  have plain {T : Finset α} {n : ℕ} : T ∈ faces V ∅ n ↔ T ⊆ V ∧ T.card = n := by
    simp [mem_faces]
  have sol {F : Family α} (f : Fresh V t k P F) :
      Solves V ∅ k t t (uncovered V t P) F := by
    refine ⟨fun B hB => plain.mpr (f.2.1 B hB), f.1, ?_⟩
    intro T hT
    obtain ⟨sub, size⟩ := plain.mp hT
    exact f.2.2 T sub size
  exact unique hk (le_refl t) (sol a) (sol b)

/-- Uniqueness at the threshold requires no further divisors once two
retaining designs have been supplied. Neither has a size premise. -/
theorem determined (hk : t ≤ k) (short : (P.card + t) * k.choose t = V.card.choose t)
    (a : Retains V t k P C) (b : Retains V t k P D) : C = D := by
  have same := fresh_unique hk (extract hk short a) (extract hk short b)
  calc
    C = (C \ P) ∪ P := (sdiff_union_of_subset a.1).symm
    _ = (D \ P) ∪ P := by rw [same]
    _ = D := sdiff_union_of_subset b.1

/-- The volume identity supplies rank zero. Proper ranks suffice for the
other tests. Failure of a required pair test rules out even existence. -/
theorem decision (ht : 2 ≤ t) (hk : t < k) (width : P ⊆ V.powersetCard k)
    (pack : ∀ T ∈ V.powersetCard t, load P T ≤ 1)
    (short : (P.card + t) * k.choose t = V.card.choose t)
    (divs : ∀ i : ℕ, 1 ≤ i → i < t →
      (k - i).choose (t - i) ∣ (V.card - i).choose (t - i)) :
    (∃ D, Retains V t k P D) ↔ PairRepairs V t k P := by
  have passage : (∃ D, Retains V t k P D) ↔ ∃! C, Fresh V t k P C := by
    constructor
    · rintro ⟨D, r⟩
      have f := extract hk.le short r
      exact ⟨D \ P, f, fun _ g => fresh_unique hk.le g f⟩
    · rintro ⟨C, f, _⟩
      exact ⟨C ∪ P, restore hk.le width pack f⟩
  have rows : ∀ T ∈ uncovered V t P, T ⊆ V ∧ T.card = t :=
    fun _ h => mem_powersetCard.mp (mem_filter.mp h).1
  have checks : ∀ I : Finset α, I ⊆ V → 1 ≤ I.card → I.card < t →
      (k - I.card).choose (t - I.card) ∣ load (uncovered V t P) I := by
    intro I hi lo lt
    exact uncovered_divisor width pack hk.le hi lt.le (divs I.card lo lt)
  have pair := boundary_iff V t k (uncovered V t P) ht hk rows
    (uncovered_size width pack hk.le short) checks
  refine passage.trans (pair.trans ?_)
  constructor
  · intro tests I hi ci need
    obtain ⟨F, n, fitted, hit⟩ := tests I hi ci ((trigger ht hk.le width pack hi ci).mpr need)
    refine ⟨F, n, fitted, ?_⟩
    intro J hj cj
    exact (hit J hj cj).trans (edge P ht hi ci hj cj)
  · intro tests I hi ci need
    obtain ⟨F, n, fitted, hit⟩ := tests I hi ci ((trigger ht hk.le width pack hi ci).mp need)
    refine ⟨F, n, fitted, ?_⟩
    intro J hj cj
    exact (hit J hj cj).trans (edge P ht hi ci hj cj).symm

/-- The one-branch test applied directly to the leave of the given packing.
The rank is r + 2. The old blocks must survive without any change. -/
theorem steiner_path (V : Finset α) (r k : ℕ) (P : Family α)
    (hk : r + 2 < k) (width : P ⊆ V.powersetCard k)
    (pack : ∀ T ∈ V.powersetCard (r + 2), load P T ≤ 1)
    (short : (P.card + (r + 2)) * k.choose (r + 2) = V.card.choose (r + 2))
    (divs : ∀ i : ℕ, 1 ≤ i → i < r + 2 →
      (k - i).choose (r + 2 - i) ∣ (V.card - i).choose (r + 2 - i)) (b : Bool) :
    follows V r ∅ k (uncovered V (r + 2) P) b ↔
      (b = true ↔ ∃ D, Retains V (r + 2) k P D) := by
  have plain {T : Finset α} {n : ℕ} : T ∈ faces V ∅ n ↔ T ⊆ V ∧ T.card = n := by
    simp [mem_faces]
  have rows : uncovered V (r + 2) P ⊆ faces V ∅ (r + 2) :=
    fun _ h => plain.mpr (mem_powersetCard.mp (mem_filter.mp h).1)
  have checks : Checks V ∅ k (r + 2) (r + 1) (uncovered V (r + 2) P) := by
    intro i lo hi I hI
    obtain ⟨sub, card⟩ := plain.mp hI
    subst i
    exact uncovered_divisor width pack hk.le sub (by omega) (divs I.card lo (by omega))
  have test := path_iff V r ∅ k _ (empty_subset V) hk rows
    (uncovered_size width pack hk.le short) checks b
  refine test.trans (iff_congr Iff.rfl ?_)
  constructor
  · rintro ⟨C, s, _⟩
    have fresh : Fresh V (r + 2) k P C :=
      ⟨s.size, fun _ h => plain.mp (s.blocks h),
        fun T sub size => s.rows T (plain.mpr ⟨sub, size⟩)⟩
    exact ⟨C ∪ P, restore hk.le width pack fresh⟩
  · rintro ⟨D, h⟩
    have f := extract hk.le short h
    have s : Solves V ∅ k (r + 2) (r + 2) (uncovered V (r + 2) P) (D \ P) := by
      refine ⟨fun B hB => plain.mpr (f.2.1 B hB), f.1, ?_⟩
      intro T hT
      obtain ⟨sub, size⟩ := plain.mp hT
      exact f.2.2 T sub size
    exact ⟨D \ P, s, fun _ w => unique hk.le (le_refl _) w s⟩

end Threshold

/-- An admissible index-one packing exactly t blocks short. Both existence
and unique existence are decided by the old incidence counts and the
uncovered pairs at each two-unit anchor. Every completion adds exactly t. -/
theorem steiner_threshold (V : Finset α) (t k : ℕ) (P : Finset (Finset α))
    (ht : 2 ≤ t) (hk : t < k)
    (admissible : ∀ i : ℕ, i < t →
      (k - i).choose (t - i) ∣ (V.card - i).choose (t - i))
    (width : P ⊆ V.powersetCard k)
    (packing : ∀ T ∈ V.powersetCard t, (P.filter (fun B => T ⊆ B)).card ≤ 1)
    (missing : P.card + t = V.card.choose t / k.choose t) :
    ((∃ D : Finset (Finset α), P ⊆ D ∧ D ⊆ V.powersetCard k ∧
      ∀ T ∈ V.powersetCard t, (D.filter (fun B => T ⊆ B)).card = 1) ↔
      ∀ I : Finset α, I ⊆ V → I.card = t - 2 →
        ((P.filter (fun B => I ⊆ B)).card + 2) * (k - I.card).choose 2 =
          (V.card - I.card).choose 2 →
        ∃ F : Finset (Finset α), F.card = 2 ∧ (∀ B ∈ F, B ⊆ V ∧ I ⊆ B ∧ B.card = k) ∧
          ∀ J : Finset α, J ⊆ V \ I → J.card = 2 →
            (F.filter (fun B => J ⊆ B)).card =
              if (P.filter (fun B => I ∪ J ⊆ B)).card = 0 then 1 else 0) ∧
    ((∃! D : Family α, Retains V t k P D) ↔ PairRepairs V t k P) ∧
    (∀ D : Family α, Retains V t k P D → (D \ P).card = t) := by
  have div : k.choose t ∣ V.card.choose t := by
    simpa using admissible 0 (by omega)
  have short : (P.card + t) * k.choose t = V.card.choose t := by
    rw [missing]
    exact Nat.div_mul_cancel div
  have test := Threshold.decision ht hk width packing short (fun i _ lt => admissible i lt)
  refine ⟨test, ?_, fun _ r => Retains.fresh_size r hk.le short⟩
  constructor
  · rintro ⟨D, r, _⟩
    exact test.mp ⟨D, r⟩
  · intro p
    obtain ⟨D, r⟩ := test.mpr p
    exact ⟨D, r, fun _ h => Threshold.determined hk.le short h r⟩

end SimpleLeave
