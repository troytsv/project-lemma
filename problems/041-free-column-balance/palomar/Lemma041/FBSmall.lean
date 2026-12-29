module

public import Lemma041.FBChains
public import Lemma041.FBHall

@[expose] public section

namespace FreeBalance
open Finset
variable {α ι : Type*} [DecidableEq α]

/-- Extend small incomparable sets to the middle size on the old rows alone.
Every extension contains the prescribed row. -/
theorem extendSmall [Finite ι] (s : Finset α) (p : α) (hp : p ∈ s)
    (q t : ℕ) (room : 3 * t + 2 ≤ s.card) (ht : 0 < t)
    (gap : t + 2 ≤ q) (sum : t + q < s.card)
    (A : ι → Finset α) (hs : ∀ i, A i ⊆ s)
    (anti : ∀ i j, A i ⊆ A j → i = j) (small : ∀ i, (A i).card ≤ t) :
    ∃ B : ι → Finset α, Function.Injective B ∧
      ∀ i, B i ⊆ s ∧ (B i).card = q ∧ A i ⊆ B i ∧ p ∈ B i := by
  obtain ⟨T, inj, top⟩ := level s A t hs anti small (fun i => by have := small i; omega)
  obtain ⟨R, ir, mid⟩ := nextLevel s p hp t room ht T inj (fun i => (top i).2)
  have hanti (i j : ι) (h : R i ⊆ R j) : i = j := by
    apply ir
    exact eq_of_subset_of_card_le h (by rw [(mid i).2.1, (mid j).2.1])
  obtain ⟨L, il, lifted⟩ := level (s.erase p) R (q-1) (fun i => (mid i).1) hanti
    (fun i => by rw [(mid i).2.1]; omega)
    (fun i => by rw [(mid i).2.1, card_erase_of_mem hp]; omega)
  have miss (i : ι) : p ∉ L i := fun h => notMem_erase p s ((lifted i).2.1 h)
  refine ⟨fun i => insert p (L i), ?_, fun i => ?_⟩
  · intro i j e
    apply il
    have h := congrArg (fun u : Finset α => u.erase p) e
    simpa only [erase_insert (miss i), erase_insert (miss j)] using h
  · refine ⟨insert_subset hp ((lifted i).2.1.trans (erase_subset p s)), ?_, ?_, mem_insert_self ..⟩
    · rw [card_insert_of_notMem (miss i), (lifted i).2.2]; omega
    · exact (top i).1.trans ((mid i).2.2.trans (insert_subset_insert p (lifted i).1))

end FreeBalance
