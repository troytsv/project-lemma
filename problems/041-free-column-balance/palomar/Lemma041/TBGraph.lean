module

public import Lemma041.TGCost
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! The columns are the actual edges of the complete bipartite graph and one free bit. -/

namespace TestGraph.Bip
open Finset

abbrev Vertex (a b : ℕ) := Fin a ⊕ Fin b
abbrev Edge (a b : ℕ) := Fin a × Fin b

def ends (a b : ℕ) (e : Edge a b) : Finset (Vertex a b) :=
  {Sum.inl e.1, Sum.inr e.2}

variable {a b : ℕ}

def side : Vertex a b → Bool
  | .inl _ => false
  | .inr _ => true

theorem vertex_card (a b : ℕ) : Fintype.card (Vertex a b) = a + b := by
  simp [Vertex]

theorem cross_iff (D : Finset (Vertex a b)) (c : Vertex a b → Bool) :
    Proper (ends a b) D c ↔
    ∀ i j, Sum.inl i ∉ D → Sum.inr j ∉ D → c (.inl i) ≠ c (.inr j) := by
  constructor
  · intro h i j
    exact h (i,j) (.inl i) (.inr j) (by simp [ends]) (by simp [ends]) (by simp)
  · intro h e x y hx hy ne xd yd
    simp only [ends, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (ne rfl).elim
    · exact h _ _ xd yd
    · exact Ne.symm (h _ _ yd xd)
    · exact (ne rfl).elim

theorem side_proper (D : Finset (Vertex a b)) : Proper (ends a b) D side := by
  apply (cross_iff _ _).2
  intro i j _ _
  exact Bool.false_ne_true

theorem good (ha : 2 ≤ a) (hab : a ≤ b) (hn : 5 ≤ a + b) : Good (ends a b) := by
  have cross (x y : Vertex a b) (hxy : x ≠ y) (e : Adj (ends a b) x y) :
      side x ≠ side y := by
    obtain ⟨k,hx,hy⟩ := e
    exact side_proper ∅ k x y hx hy hxy (by simp) (by simp)
  constructor
  · rw [vertex_card]
    exact hn
  · intro e
    simp [ends]
  · intro e f h
    have h₁ : Sum.inl e.1 ∈ ends a b f := h ▸ (by simp [ends] : Sum.inl e.1 ∈ ends a b e)
    have h₂ : Sum.inr e.2 ∈ ends a b f := h ▸ (by simp [ends] : Sum.inr e.2 ∈ ends a b e)
    exact Prod.ext (by simpa [ends] using h₁) (by simpa [ends] using h₂)
  · intro x
    cases x with
    | inl i =>
      exact ⟨(i,⟨0,by omega⟩), (i,⟨1,by omega⟩),
        fun h => Nat.zero_ne_one (congrArg (fun e : Edge a b => e.2.val) h),
        by simp [ends], by simp [ends]⟩
    | inr j =>
      exact ⟨(⟨0,by omega⟩,j), (⟨1,by omega⟩,j),
        fun h => Nat.zero_ne_one (congrArg (fun e : Edge a b => e.1.val) h),
        by simp [ends], by simp [ends]⟩
  · intro x y z xy yz zx e f k
    exact (by decide : ∀ p q r : Bool, p ≠ q → q ≠ r → r ≠ p → False)
      _ _ _ (cross x y xy e) (cross y z yz f) (cross z x zx k)

def left (a b : ℕ) : Finset (Vertex a b) :=
  (univ : Finset (Fin a)).disjSum ∅

def right (a b : ℕ) : Finset (Vertex a b) :=
  (∅ : Finset (Fin a)).disjSum univ

theorem left_card (a b : ℕ) : (left a b).card = a := by simp [left]
theorem right_card (a b : ℕ) : (right a b).card = b := by simp [right]

theorem class_total (D : Finset (Vertex a b)) (c : Vertex a b → Bool) :
    classSize D c false + classSize D c true + D.card = a + b := by
  have h := countU_total (build (ends a b) D c)
  rw [build_count, build_count, build_size, vertex_card] at h
  omega

/-- A single survivor from the first side confines its entire color class there. -/
theorem class_bound {D : Finset (Vertex a b)} {c : Vertex a b → Bool}
    (h : Proper (ends a b) D c) (i : Fin a) (hi : Sum.inl i ∉ D) :
    classSize D c (c (.inl i)) ≤ a := by
  apply le_trans _ (left_card a b).le
  apply card_le_card
  intro x hx
  obtain ⟨_, hx, eq⟩ := mem_filter.mp hx
  cases x with
  | inl j => simp [left]
  | inr j => exact ((cross_iff D c).1 h i j hi hx eq.symm).elim

theorem deletion_lower {D : Finset (Vertex a b)} {c : Vertex a b → Bool}
    (h : Proper (ends a b) D c) (hb : EvenClasses D c) :
    min a (b - a - 1) ≤ D.card := by
  by_cases all : left a b ⊆ D
  · exact (min_le_left _ _).trans (by simpa only [left_card] using card_le_card all)
  have hmiss : ∃ i : Fin a, Sum.inl i ∉ D := by
    by_contra hn
    apply all
    rintro (i|j) hx
    · exact Classical.byContradiction (fun hd => hn ⟨i, hd⟩)
    · simp [left] at hx
  obtain ⟨i, hi⟩ := hmiss
  have hx := class_bound h i hi
  have ht := class_total D c
  unfold EvenClasses Within at hb
  cases he : c (Sum.inl i) <;> rw [he] at hx <;> omega

end TestGraph.Bip
