module

public import Lemma041.FBShadow
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-! To give every support a common point, allow one more step in rank on
the remaining ground set. Count the two immediate upper shadows in turn. -/
namespace FreeBalance
open Finset
variable {α ι : Type*} [DecidableEq α]

private theorem slots (m t x z u d : ℕ) (room : 3 * t + 4 ≤ m)
    (hx : x ≤ u) (hz : z * (m - t) ≤ u * (t+1))
    (hu : u * (m - (t+1)) ≤ d * (t+1+1)) : z + x ≤ d := by
  have z2 : 2 * z ≤ u := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left z (by omega : 2 * (t+1) ≤ m - t)).trans hz
  have u3 : 3 * u ≤ 2 * d := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (t+1))
    rw [Nat.mul_assoc 2 d, Nat.mul_comm 3 u, Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left 2 hu)
    rw [Nat.mul_left_comm 2 u]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Distinct sets already brought to a common level have distinct
extensions with a specified point. -/
theorem nextLevel [Finite ι] (s : Finset α) (p : α) (hp : p ∈ s)
    (t : ℕ) (room : 3 * t + 2 ≤ s.card) (ht : 0 < t)
    (A : ι → Finset α) (ha : Function.Injective A)
    (hs : ∀ i, A i ⊆ s ∧ (A i).card = t) :
    ∃ F : ι → Finset α, Function.Injective F ∧
      ∀ i, F i ⊆ s.erase p ∧ (F i).card = t + 1 ∧ A i ⊆ insert p (F i) := by
  obtain _|t := t
  · omega
  let Y := s.erase p
  have hr : 3 * t + 4 ≤ Y.card := by
    dsimp [Y]
    rw [card_erase_of_mem hp]
    omega
  let W (i : ι) := ((powersetCard (t+1+1) Y).filter (fun y => A i ⊆ insert p y))
  suffices hall : ∀ S : Finset ι, S.card ≤ (S.biUnion W).card by
    obtain ⟨F, hf, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' W).mp hall
    refine ⟨F, hf, fun i => ?_⟩
    obtain ⟨inY, sub⟩ := mem_filter.mp (ok i)
    exact ⟨(mem_powersetCard.mp inY).1, (mem_powersetCard.mp inY).2, sub⟩
  intro S
  let Z := S.filter (fun i => p ∈ A i)
  let X := S.filter (fun i => p ∉ A i)
  let U := (powersetCard (t+1) Y).filter (fun y => ∃ i ∈ S, A i ⊆ insert p y)
  have uz (y) (hy : y ∈ U) : y ⊆ Y ∧ y.card = t+1 :=
    mem_powersetCard.mp (mem_filter.mp hy).1
  have hX : X.card ≤ U.card := by
    apply card_le_card_of_injOn A _ ha.injOn
    intro i hi
    obtain ⟨h, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_erase.mpr ⟨(hs i).1,he⟩, (hs i).2⟩, i,h,subset_insert _ _⟩
  have hZ : Z.card * (Y.card - t) ≤ U.card * (t + 1) := by
    apply growth Y Z (fun i => (A i).erase p) U t _ _ (fun y h => (uz y h).2)
    · intro i h y sub sz le
      obtain ⟨hi, hi'⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,sz⟩, i,hi, ?_⟩
      exact (insert_erase hi').symm.subset.trans (insert_subset_insert p le)
    · intro i hi
      refine ⟨erase_subset_erase _ (hs i).1, ?_⟩
      rw [card_erase_of_mem (mem_filter.mp hi).2, (hs i).2]
      rfl
    · intro i hi j hj e
      apply ha
      calc
        A i = insert p ((A i).erase p) := (insert_erase (mem_filter.mp hi).2).symm
        _ = insert p ((A j).erase p) := congrArg (insert p) e
        _ = A j := insert_erase (mem_filter.mp hj).2
  have hU : U.card * (Y.card - (t+1)) ≤ (S.biUnion W).card * (t+1+1) := by
    refine growth Y U id _ (t+1) uz (Function.injective_id.injOn) ?_ ?_
    · intro y h
      obtain ⟨i,_, hw⟩ := mem_biUnion.mp h
      exact (mem_powersetCard.mp (mem_filter.mp hw).1).2
    · intro a ha' y sub sz le
      obtain ⟨i, hi,hai⟩ := (mem_filter.mp ha').2
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,sz⟩,
        hai.trans (insert_subset_insert p le)⟩⟩
  rw [← card_filter_add_card_filter_not (s := S) (fun i => p ∈ A i)]
  exact slots _ _ _ _ _ _ hr hX hZ hU

end FreeBalance
