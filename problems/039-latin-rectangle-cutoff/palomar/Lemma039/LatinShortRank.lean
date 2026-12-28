module

public import Lemma039.Stack

@[expose] public section

/-! Each row is restricted to the same surviving labels, with an arbitrary common enumeration. -/
open Finset LatinGrid
noncomputable section
namespace LatinShort
variable {N n k : ℕ}

abbrev Enum (D : Finset (Fin N)) (n : ℕ) := Fin n ≃ ↥(Dᶜ)

def enumerate (D : Finset (Fin N)) : Enum D (N - D.card) :=
  (Fintype.equivFinOfCardEq (α := ↥(Dᶜ)) (by simp)).symm

variable {D : Finset (Fin N)}

def label (e : Enum D n) (x : Fin n) : Fin N := (e x).val

theorem label_inj (e : Enum D n) : Function.Injective (label e) :=
  fun _ _ h => e.injective (Subtype.ext h)

theorem kept (e : Enum D n) (x : Fin n) : label e x ∉ D :=
  mem_compl.mp (e x).property

theorem sizes (e : Enum D n) : n + D.card = N := by
  have he : n = N - D.card := by simpa using Fintype.card_congr e
  have h : D.card ≤ N := by simpa using card_le_univ D
  omega

theorem partition_sum {α : Type} [AddCommMonoid α] (e : Enum D n) (f : Fin N → α) :
    (∑ x, f (label e x)) + ∑ z ∈ D, f z = ∑ z, f z := by
  have h : (∑ x, f (label e x)) = ∑ z ∈ Dᶜ, f z :=
    (e.sum_comp (fun z => f z.val)).trans (sum_coe_sort Dᶜ f)
  rw [h]
  exact sum_compl_add_sum D f

def rank (f : Fin n → Fin N) (x : Fin n) : Fin n :=
  ⟨(univ.filter fun y => f y < f x).card, by
    have h : (univ.filter fun y => f y < f x) ⊂ univ :=
      filter_ssubset.mpr ⟨x,mem_univ _,lt_irrefl _⟩
    simpa only [card_univ,Fintype.card_fin] using card_lt_card h⟩

theorem rank_lt {f : Fin n → Fin N} {x y : Fin n} :
    rank f x < rank f y ↔ f x < f y := by
  have sub : ∀ {i j}, f i ≤ f j →
      (univ.filter fun z => f z < f i) ⊆ (univ.filter fun z => f z < f j) := by
    intro i j h z hz
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hz).2 h⟩
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge (card_le_card (sub h'))) h
  · intro h
    exact card_lt_card ((ssubset_iff_of_subset (sub h.le)).mpr
      ⟨x, mem_filter.mpr ⟨mem_univ _,h⟩, fun hx => (lt_irrefl _) (mem_filter.mp hx).2⟩)

theorem rank_inj {f : Fin n → Fin N} (hf : Function.Injective f) :
    Function.Injective (rank f) := by
  intro x y h
  apply hf
  rcases lt_trichotomy (f x) (f y) with h'|h'|h'
  · exact ((ne_of_lt (rank_lt.mpr h')) h).elim
  · exact h'
  · exact ((ne_of_lt (rank_lt.mpr h')) h.symm).elim

def shrink (P : Layout k N) (e : Enum D n) : Layout k n :=
  fun i => Equiv.ofBijective (rank (P i ∘ label e))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨rank_inj ((P i).injective.comp (label_inj e)),rfl⟩)

theorem strict (P : Layout k N) (e : Enum D n) (i : Fin k) (x y : Fin n) :
    shrink P e i x < shrink P e i y ↔ P i (label e x) < P i (label e y) :=
  rank_lt (f := P i ∘ label e)

theorem rank_sum (P : Layout k N) (e : Enum D n) (i : Fin k) (x : Fin n) :
    (∑ y, if P i (label e y) < P i (label e x) then (1:ℚ) else 0) =
      ((shrink P e i x).val : ℚ) := by
  rw [Finset.sum_boole]
  rfl

end LatinShort
end
