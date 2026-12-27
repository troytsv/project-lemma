module

public import Lemma036.Distant

@[expose] public section

open Finset
namespace LatinGrid

variable {a b k n m s : ℕ} [NeZero m] [NeZero a] [NeZero b]

def rush (s : ℕ) (x t : Fin n) (g : Draw m n) : Prop :=
  s ≤ ((shortSide s x (g x) t).filter (fun j => t.val ≤ (placed g j x).val)).card ∨
  s ≤ ((longSide s x (g x) t).filter (fun j => (placed g j x).val ≤ t.val)).card

def crowded (s : ℕ) (g : Draw m n) : Prop := ∃ x t, rush s x t g

theorem rush_budget (x t : Fin n) (hs : 0 < s) (hn : n ≤ s^2)
    (hm : sigma m ≤ 4) (hmn : m < n) :
    odds (rush (m:=m) s x t) ≤ 2 * costBit s := by
  unfold odds
  rw [resample x]
  apply ave_le
  intro p
  have hh := (odds_or _ _).trans (add_le_add
      (upward_rare x p t hs hn hm hmn) (downward_rare x p t hs hn hm hmn))
  unfold rush
  simp only [Function.update_self]
  rw [two_mul]
  exact hh

theorem crowded_budget (hs : 0 < s) (hn : n ≤ s^2)
    (hm : sigma m ≤ 4) (hmn : m < n) :
    odds (crowded (n:=n) (m:=m) s) ≤ (n:ℚ) * (n * (2 * costBit s)) := by
  have h := odds_any (fun x (g : Draw m n) => ∃ t, rush s x t g)
    (fun x => odds_any (rush s x) (fun t => rush_budget x t hs hn hm hmn))
  rw [Fintype.card_fin] at h
  exact h

def stackBad (s : ℕ) (z : Choices a b n) : Prop := crowded s z.1 ∨ crowded s z.2

theorem stack_budget (hs : 0 < s) (hn : n ≤ s^2)
    (ha : sigma a ≤ 4) (hb : sigma b ≤ 4) (han : a < n) (hbn : b < n) :
    odds (stackBad (n:=n) (a:=a) (b:=b) s) ≤ 1/4 := by
  have e : odds (fun z : Choices a b n => crowded s z.1) = odds (crowded (n:=n) (m:=a) s) := by
    simp only [odds,ave_prod,ave_const]
  have f : odds (fun z : Choices a b n => crowded s z.2) = odds (crowded (n:=n) (m:=b) s) := by
    simp only [odds,ave_prod,ave_const]
  apply (odds_or (fun z : Choices a b n => crowded s z.1) (fun z => crowded s z.2)).trans
  rw [e,f]
  linarith only [crowded_budget hs hn ha han,crowded_budget hs hn hb hbn,bit_budget hs hn]

end LatinGrid
