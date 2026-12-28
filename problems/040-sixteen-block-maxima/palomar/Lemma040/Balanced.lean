module

public import Lemma040.Passage
public import Lemma040.Packed

@[expose] public section

/- A key may be sparse. The physical family occurs at a leaf, never at the
   routing test. The reader compares the whole key once more at that leaf. -/
namespace Road
open Moves

inductive Tree where
  | leaf (address : Nat) (entry : List Nat)
  | fork (pivot : Nat) (left right : Tree)

namespace Tree

def packed (size address word : Nat) : Tree :=
  .leaf address (Cov.Pack.decode size word)

def rows : Tree → Families
  | .leaf _ a => [a]
  | .fork _ l r => l.rows ++ r.rows

def count : Tree → Nat
  | .leaf .. => 1
  | .fork _ l r => l.count + r.count

theorem length (s : Tree) : s.rows.length = s.count := by
  induction s with
  | leaf => rfl
  | fork k l r hl hr => simp only [rows, count, List.length_append, hl, hr]

def find : Tree → Nat → Option (List Nat)
  | .leaf k a, i => if i = k then some a else none
  | .fork k l r, i => if i < k then l.find i else r.find i

theorem member {s i a} (hit : find s i = some a) : a ∈ s.rows := by
  induction s with
  | leaf k b =>
    simp only [find] at hit
    split at hit
    · cases hit
      exact .head _
    · contradiction
  | fork k l r hl hr =>
    rw [find] at hit
    apply List.mem_append.mpr
    split at hit
    · exact .inl (hl hit)
    · exact .inr (hr hit)

/-- Count comparisons, including the final equality, for any hit or miss. -/
def visits : Tree → Nat → Nat
  | .leaf .., _ => 1
  | .fork k l r, i => (if i < k then l.visits i else r.visits i) + 1

def depth : Tree → Nat
  | .leaf .. => 1
  | .fork _ l r => max l.depth r.depth + 1

theorem bound (s : Tree) (i : Nat) : s.visits i ≤ s.depth := by
  induction s with
  | leaf => exact Nat.le_refl _
  | fork k l r hl hr =>
    rw [visits, depth]
    apply Nat.succ_le_succ
    split
    · exact Nat.le_trans hl (Nat.le_max_left _ _)
    · exact Nat.le_trans hr (Nat.le_max_right _ _)

theorem positive (s : Tree) : 1 ≤ s.count := by
  induction s with
  | leaf => exact Nat.le_refl _
  | fork k l r hl hr => rw [count]; omega

def halves : Tree → Bool
  | .leaf .. => true
  | .fork _ l r =>
    (l.halves && r.halves) && (decide (l.count ≤ r.count) && decide (r.count ≤ l.count+1))

/-- At most one key comparison per bisection, then the terminal test.
    The bound is in terms of stored families, irrespective of sparse key gaps.
    It counts lookup comparisons only, excluding decoding or checking a map. -/
theorem log_bound {s : Tree} (balanced : s.halves = true)
    (q : Nat) (small : s.count ≤ 2^q) (i : Nat) : s.visits i ≤ q+1 := by
  induction s generalizing q with
  | leaf => exact Nat.succ_le_succ (Nat.zero_le q)
  | fork k l r hl hr =>
    rw [count] at small
    cases q with
    | zero =>
      have ll := positive l
      have rr := positive r
      rw [Nat.pow_zero] at small
      omega
    | succ q =>
      simp only [halves, Bool.and_eq_true, decide_eq_true_eq] at balanced
      rw [Nat.pow_succ] at small
      rw [visits]
      apply Nat.succ_le_succ
      split
      · exact hl balanced.1.1 q (by omega)
      · exact hr balanced.1.2 q (by omega)

/-- Each branch has disjoint address ranges. The second test rules out
    hiding a valid leaf behind a bad pivot. No sequential scan occurs in find. -/
def audit (n : Nat) : Tree → Nat → Nat → Bool
  | .leaf k a, lo, hi =>
    (decide (lo ≤ k) && decide (k < hi)) && (a.length == n && Cov.ok a)
  | .fork k l r, lo, hi =>
    (decide (lo < k) && decide (k < hi)) && (audit n l lo k && audit n r k hi)

theorem branch {n k l r lo hi}
    (left : audit n l lo k = true) (right : audit n r k hi = true)
    (p : lo < k ∧ k < hi) : audit n (.fork k l r) lo hi = true := by
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨p,left,right⟩

theorem readback {n s lo hi} (ok : audit n s lo hi = true) :
    ∀ a ∈ s.rows, (Question.legal a ∧ a.length = n) ∧
      ∃ i, lo ≤ i ∧ i < hi ∧ s.find i = some a := by
  induction s generalizing lo hi with
  | leaf k a =>
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    intro b hb
    obtain rfl : b = a := List.mem_singleton.mp hb
    exact ⟨⟨Cov.ok_family ok.2.2,ok.2.1⟩, k, ok.1.1, ok.1.2, by simp [find]⟩
  | fork k l r hl hr =>
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro b hb
    rcases List.mem_append.mp hb with left|right
    · obtain ⟨good,i,low,high,hit⟩ := hl ok.2.1 b left
      exact ⟨good,i,low,Nat.lt_trans high ok.1.2, by simp only [find, high, ite_true, hit]⟩
    · obtain ⟨good,i,low,high,hit⟩ := hr ok.2.2 b right
      exact ⟨good,i,Nat.le_trans (Nat.le_of_lt ok.1.1) low,high,
             by simp only [find, Nat.not_lt.mpr low, ite_false, hit]⟩

def ready (s : Tree) (n : Nat) : Prop :=
  ∀ a ∈ s.rows, Question.legal a ∧ a.length = n

theorem shape {n s lo hi} (ok : audit n s lo hi = true) : s.ready n :=
  fun a ha => (readback ok a ha).1

/-- Each *source* occurrence must name its own exact physical destination. -/
def hits (s : Tree) : Families → List Nat → Bool
  | [], [] => true
  | a :: rel, i :: is => s.find i == some a && s.hits rel is
  | _, _ => false

theorem included {s rel is} (ok : hits s rel is = true) : rel ⊆ s.rows := by
  induction rel generalizing is with
  | nil => exact List.nil_subset _
  | cons a rel ih =>
    cases is with
    | nil => contradiction
    | cons i is =>
      simp only [hits, Bool.and_eq_true, beq_iff_eq] at ok
      intro t ht
      rcases List.mem_cons.mp ht with rfl|later
      · exact member ok.1
      exact ih ok.2 later

end Tree

theorem extend {c n P U s}
    (h : Book c n P U) (covers : U ⊆ Tree.rows s) (ok : s.ready (n+1)) :
    Book c n P s.rows := by
  refine ⟨?_,ok⟩
  intro a ha
  obtain ⟨z,step,sub⟩ := h.domain a ha
  exact ⟨z,step,fun {_} ht => covers (sub ht)⟩

theorem both {U V Z : Families} (h : U ⊆ Z) (g : V ⊆ Z) : U ++ V ⊆ Z := by
  intro a h'
  exact (List.mem_append.mp h').elim (fun hu => h hu) (fun hv => g hv)

end Road
