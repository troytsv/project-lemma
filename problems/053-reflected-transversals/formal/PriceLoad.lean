import PriceScalar

namespace RealPrice

variable {ι : Type*}

lemma load_small {s : ℕ} {x : ℝ} (v : Valid s x) (h : 1/4 ≤ x) :
    2 + 47*x/4 ≤ C s x := by
  have hs : (s : ℝ) < 4 := by linarith only [v.2.2.2, h]
  have hn : s < 4 := by exact_mod_cast hs
  exact small v (Nat.le_of_lt_succ hn)

lemma load_two {s : ℕ} {x : ℝ} (v : Valid s x) (h : 9/20 ≤ x) :
    2 + 29*x/2 ≤ C s x := by
  have hs : (s : ℝ) < 3 := by linarith only [v.2.2.2, h]
  have hn : s < 3 := by exact_mod_cast hs
  exact two v (Nat.le_of_lt_succ hn)

private lemma load_ordered {s t : ℕ} {x y : ℝ} (v : Valid s x) (w : Valid t y)
    (total : x+y = 1) (xy : x ≤ y) : 69/4 ≤ C s x + C t y := by
  by_cases a : 1/4 ≤ x
  · have b := load_two w (by linarith only [total, xy])
    by_cases c : 9/20 ≤ x
    · linarith only [total, load_two v c, b]
    · linarith only [total, c, load_small v a, b]
  · have ht : (t : ℝ) < 2 := by linarith only [w.2.2.2, a, total]
    have hn : t < 2 := by exact_mod_cast ht
    have he := Nat.le_antisymm (Nat.le_of_lt_succ hn) w.1
    linarith only [total, a, adjusted v, one w he]

private lemma load_three {s t u : ℕ} {x y z : ℝ}
    (v : Valid s x) (w : Valid t y) (r : Valid u z) (total : x+(y+z) = 1) :
    69/4 ≤ C s x + (C t y + C u z) := by
  -- One weight at least 9/20 suffices. Otherwise two must be at least 1/4.
  by_cases a : 9/20 ≤ x
  · linarith only [total, a, load_two v a, adjusted w, adjusted r]
  by_cases b : 9/20 ≤ y
  · linarith only [total, b, adjusted v, load_two w b, adjusted r]
  by_cases c : 9/20 ≤ z
  · linarith only [total, c, adjusted v, adjusted w, load_two r c]
  by_cases d : 1/4 ≤ x
  · by_cases e : 1/4 ≤ y
    · linarith only [total, load_small v d, load_small w e, adjusted r]
    · have f : 1/4 ≤ z := by linarith only [total, a, e]
      linarith only [total, load_small v d, adjusted w, load_small r f]
  · have e : 1/4 ≤ y := by linarith only [total, c, d]
    have f : 1/4 ≤ z := by linarith only [total, b, d]
    linarith only [total, adjusted v, load_small w e, load_small r f]

lemma adjusted_sum {S : Finset ι} {s : ι → ℕ} {x : ι → ℝ}
    (g : Good S s x 1) :
    3/2 * (S.card : ℝ) + 47 * mass S x / 4 ≤ cost S s x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass, cost]
  | @insert i S hi ih =>
    have v := (g i (Finset.mem_insert_self i S)).1
    have h := ih (fun j hj => g j (Finset.mem_insert_of_mem hj))
    unfold mass cost at h ⊢
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      Finset.sum_insert hi, Finset.sum_insert hi]
    linarith only [h, adjusted v]

theorem unit_cost {S : Finset ι} {s : ι → ℕ} {x : ι → ℝ}
    (g : Good S s x 1) (wx : mass S x = 1) : 69/4 ≤ cost S s x := by
  classical
  by_cases h : 4 ≤ S.card
  · have hr : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h
    linarith only [adjusted_sum g, hr, wx]
  have sizes : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases sizes with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0] at wx
    simp [mass] at wx
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have v := (g i (by simp)).1
    have hp : (1 : ℝ) ≤ (s i : ℝ) := by exact_mod_cast v.1
    simp [mass] at wx
    linarith only [hp, wx, v.2.2.2]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    have v := (g i (by simp)).1
    have w := (g j (by simp)).1
    simp [mass, hij] at wx
    simp [cost, hij]
    rcases le_total (x i) (x j) with hle | hle
    · exact load_ordered v w wx hle
    · rw [add_comm]
      exact load_ordered w v ((add_comm _ _).trans wx) hle
  · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp h3
    have v := (g i (by simp)).1
    have w := (g j (by simp)).1
    have r := (g k (by simp)).1
    simp [mass, hij, hik, hjk] at wx
    simp [cost, hij, hik, hjk]
    exact load_three v w r wx

end RealPrice
