module

public import Lemma041.FBSpec

@[expose] public section

namespace FreeBalance
open Finset
variable {α ι γ : Type*} [DecidableEq α]

/-- Distinct equal-sized columns through p have all four interactions
when their common size is at most half the number of rows. -/
theorem four {s X Y : Finset α} {p : α}
    (sub : X ⊆ s) (sub' : Y ⊆ s) (hp : p ∈ X) (hp' : p ∈ Y)
    (sz : X.card = Y.card) (room : X.card + Y.card ≤ s.card) (ne : X ≠ Y) :
    ∀ U, Side s X U → ∀ V, Side s Y V → Meet U V := by
  have diff {a b : Finset α} (d : a ≠ b) (eq : a.card = b.card) : ∃ x ∈ a, x ∉ b := by
    by_contra! bad
    exact d (eq_of_subset_of_card_le (fun _ ha => bad _ ha) eq.ge)
  rintro _ (rfl|rfl) _ (rfl|rfl)
  · exact ⟨p, hp, hp'⟩
  · obtain ⟨a,hx,hy⟩ := diff ne sz
    exact ⟨a,hx,mem_sdiff.mpr ⟨sub hx,hy⟩⟩
  · obtain ⟨a,hy,hx⟩ := diff ne.symm sz.symm
    exact ⟨a,mem_sdiff.mpr ⟨sub' hy,hx⟩,hy⟩
  · have size := card_union_add_card_inter X Y
    have pos : 0 < (X ∩ Y).card := card_pos.mpr ⟨p, mem_inter.mpr ⟨hp,hp'⟩⟩
    obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card (show (X ∪ Y).card < s.card by omega)
    exact ⟨a,mem_sdiff.mpr ⟨ha, fun h => hn (mem_union_left Y h)⟩,
      mem_sdiff.mpr ⟨ha, fun h => hn (mem_union_right X h)⟩⟩

/-- The two kinds of extension. Entries on the left are on the old
rows, those on the right on the new copies. -/
structure Parts (s d : Finset α) (p : α) (q t : ℕ)
    (X L R : ι → Finset α) : Prop where
  old : ∀ i, L i ⊆ s
  fresh : ∀ i, R i ⊆ d
  size : ∀ i, (L i).card + (R i).card = q
  keep : ∀ i, X i ⊆ L i
  pin : ∀ i, p ∈ L i
  low : ∀ i, (X i).card ≤ t → R i = ∅
  high : ∀ i, t < (X i).card → L i = insert p (X i) ∧ (p ∉ X i → p ∉ R i)
  separate : ∀ i j, (X i).card ≤ t → (X j).card ≤ t → L i = L j → i = j

theorem Parts.distinct {s d : Finset α} {p : α} {q t : ℕ}
    {A X L R : ι → Finset α} {C : γ → Finset α}
    (f : Parts s d p q t X L R) (h : Covered s A C) (side : ∀ i, Side s (A i) (X i))
    (miss : ∀ i, p ∉ X i → (X i).card + q < s.card)
    (room : 2 ≤ t → s.card < 2 * q) :
    Function.Injective (fun i => (L i).disjSum (R i)) := by
  have anti := h.anti side
  have mixed (i j : ι) (a : (X i).card ≤ t) (b : t < (X j).card)
      (e : L i = L j) (r : R i = R j) : i = j := by
    have ne : i ≠ j := fun eq => by subst j; omega
    have enough := room ((h.two side ne).trans a)
    have size := f.size j
    rw [← r, f.low i a, card_empty, (f.high j b).1] at size
    by_cases mem : p ∈ X j
    · rw [(f.high j b).1, Finset.insert_eq_of_mem mem] at e
      exact anti i j (e ▸ f.keep i)
    · rw [card_insert_of_notMem mem] at size
      have := miss j mem
      omega
  intro i j he
  obtain ⟨e,r⟩ := disjSum_inj.mp he
  rcases (show (X i).card ≤ t ∨ t < (X i).card by omega) with a|a <;>
    rcases (show (X j).card ≤ t ∨ t < (X j).card by omega) with b|b
  · exact f.separate i j a b e
  · exact mixed i j a b e r
  · exact (mixed j i b a e.symm r.symm).symm
  · rw [(f.high i a).1, (f.high j b).1] at e
    by_cases mem : p ∈ X i
    · rw [Finset.insert_eq_of_mem mem] at e
      exact (anti j i (e.symm ▸ subset_insert p (X j))).symm
    · exact anti i j ((insert_subset_insert_iff mem).mp e.le)

end FreeBalance
