module

public import Lemma041.TBGraph

@[expose] public section

/-! The optimum balanced deletion either empties one side or shortens the longer side. -/

namespace TestGraph.Bip
open Finset
variable {a b : ℕ}

theorem remove_left (a b : ℕ) :
    ∃ c : Vertex a b → Bool, Proper (ends a b) (left a b) c ∧ EvenClasses (left a b) c := by
  have available : b / 2 ≤ (right a b).card := by rw [right_card]; omega
  obtain ⟨S, sub, sz⟩ := exists_subset_card_eq available
  let c : Vertex a b → Bool := fun x => decide (x ∉ S)
  have miss (i : Fin a) : Sum.inl i ∉ S := by
    intro hi
    have := sub hi
    simp [right] at this
  have eq : (univ.filter fun x => x ∉ left a b ∧ c x = false) = S := by
    ext x
    cases x with
    | inl i => simp [left, miss i]
    | inr j => simp [left, c]
  have hcount : classSize (left a b) c false = b / 2 := by
    unfold classSize
    rw [eq, sz]
  refine ⟨c, (cross_iff _ _).2 ?_, ?_⟩
  · intro i j hi
    exact (hi (by simp [left])).elim
  · have total := class_total (left a b) c
    rw [left_card] at total
    unfold EvenClasses Within
    omega

theorem shorten (hab : a ≤ b) :
    ∃ D : Finset (Vertex a b), D.card = b - a - 1 ∧
      Proper (ends a b) D side ∧ EvenClasses D side := by
  have available : b - a - 1 ≤ (right a b).card := by rw [right_card]; omega
  obtain ⟨D, sub, sz⟩ := exists_subset_card_eq available
  have miss (i : Fin a) : Sum.inl i ∉ D := by
    intro hi
    have := sub hi
    simp [right] at this
  have eq : (univ.filter fun x => x ∉ D ∧ side x = false) = left a b := by
    ext x
    rw [mem_filter]
    cases x with
    | inl i => simp [left, side, miss i]
    | inr j => simp [left, side]
  have hcount : classSize D side false = a := by
    unfold classSize
    rw [eq, left_card]
  have total := class_total D side
  refine ⟨D, sz, side_proper D, ?_⟩
  unfold EvenClasses Within
  omega

theorem deletion_upper (hab : a ≤ b) :
    ∃ D : Finset (Vertex a b), D.card = min a (b - a - 1) ∧
      ∃ c, Proper (ends a b) D c ∧ EvenClasses D c := by
  by_cases h : a ≤ b - a - 1
  · exact ⟨left a b, (left_card a b).trans (min_eq_left h).symm, remove_left a b⟩
  · obtain ⟨D, sz, p, e⟩ := shorten hab
    exact ⟨D, sz.trans (min_eq_right (le_of_not_ge h)).symm, side, p, e⟩

/-- A witness of the specified length and a lower bound for every finite length. -/
def Ordinary {V E : Type*} (P : E → Finset V) (n : ℕ) : Prop :=
  (∃ A : Fin n → Row E, Valid P A) ∧
  ∀ m : ℕ, ∀ A : Fin m → Row E, Valid P A → n ≤ m

def BalancedMin {V E : Type*} (P : E → Finset V) (n : ℕ) : Prop :=
  (∃ A : Fin n → Row E, Valid P A ∧ Balanced A) ∧
  ∀ m : ℕ, ∀ A : Fin m → Row E, Valid P A → Balanced A → n ≤ m

theorem ordinary_min (g : Good (ends a b)) : Ordinary (ends a b) (a + b) := by
  have lb (m : ℕ) (A : Fin m → Row (Edge a b)) (h : Valid (ends a b) A) : a + b ≤ m := by
    obtain ⟨D, _, cost, _⟩ := lower g h
    rw [vertex_card, Fintype.card_fin] at cost
    omega
  refine ⟨?_, lb⟩
  obtain ⟨m, size, A, h⟩ := (ordinary_iff g 0).2 ⟨∅, le_rfl, side, side_proper ∅⟩
  rw [vertex_card, Nat.add_zero] at size
  have he := le_antisymm size (lb m A h)
  subst m
  exact ⟨A, h⟩

theorem balanced_min (g : Good (ends a b)) (hab : a ≤ b) :
    BalancedMin (ends a b) (a + b + min a (b - a - 1)) := by
  have lb (m : ℕ) (A : Fin m → Row (Edge a b)) (h : Valid (ends a b) A) (hb : Balanced A) :
      a + b + min a (b - a - 1) ≤ m := by
    obtain ⟨D, c, cost, hp, he⟩ := lower g h
    rw [vertex_card, Fintype.card_fin] at cost
    exact (Nat.add_le_add_left (deletion_lower hp (he hb)) _).trans cost
  refine ⟨?_, lb⟩
  obtain ⟨D, hD, choices⟩ := deletion_upper hab
  obtain ⟨m, size, A, h, hb⟩ := (balanced_iff g (min a (b - a - 1))).2 ⟨D, hD.le, choices⟩
  rw [vertex_card] at size
  have he := le_antisymm size (lb m A h hb)
  subst m
  exact ⟨A, h, hb⟩

theorem minima (ha : 2 ≤ a) (hab : a ≤ b) (hn : 5 ≤ a + b) :
    Ordinary (ends a b) (a + b) ∧ BalancedMin (ends a b) (a + b + min a (b - a - 1)) :=
  ⟨ordinary_min (good ha hab hn), balanced_min (good ha hab hn) hab⟩

end TestGraph.Bip
