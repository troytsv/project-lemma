import LineApplied

namespace CriticalJoin.Lines
open Finset
set_option autoImplicit false
universe u v

/-- A single minimum subfamily of the given IDs works for all indices. -/
theorem affine_ids {α : Type u} {ι : Type v} [DecidableEq α]
    (I : Finset ι) (F : ι → Finset α) (W : Finset α) (x : ι → ℝ)
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (load : ∀ p ∈ W, 1 ≤ ∑ i ∈ I, if p ∈ F i then x i else 0) :
    ∃ J ⊆ I, (∀ p ∈ W, ∃ i ∈ J, p ∈ F i) ∧
      (∀ K ⊆ I, (∀ p ∈ W, ∃ i ∈ K, p ∈ F i) → J.card ≤ K.card) ∧
      ∀ r : ℕ, 4 ≤ r → (J.card : ℝ) ≤ a r * (∑ i ∈ I, x i) + b r * W.card := by
  obtain ⟨A, sub, hit, _, _, _⟩ := Greedy.original21 nn load
  obtain ⟨J, small, size, good⟩ := choose_ids (I := I) (F := F) (V := W) (by
    intro p hp
    obtain ⟨i,hi,hip⟩ := hit p hp
    exact ⟨i,sub hi,hip⟩)
  refine ⟨J,Subset.trans small (filter_subset _ _),good,?_,?_⟩
  · exact fun _ hk cov => size.trans_le (id_bound hk cov)
  · intro r hr
    rw [size]
    exact rank_line hr nn load

theorem parameters :
    a 4 = 20 / 21 ∧ b 4 = 4 / 21 ∧ f 4 = 12 / 7 ∧
    (∀ r : ℕ, 4 ≤ r → 0 < a r ∧ 0 < b r ∧ a r = (r : ℝ) - (r : ℝ)^2 * b r) ∧
    ∀ r : ℕ, 5 ≤ r →
      b r = ((r : ℝ) - f (r-1)) / ((r : ℝ)^2 - r + 1) ∧
      f r = f (r-1) + b r ∧ a r = f r - (r : ℝ) * b r ∧
      b r < b (r-1) ∧
      ∀ L m : ℝ, (a (r-1)*L + b (r-1)*m) - (a r*L + b r*m) =
        (b (r-1) - b r) * (m - ((r : ℝ)-1)*L) := by
  refine ⟨a_four,b_four,f_four,fun _ hr => ⟨a_pos hr,b_pos hr,rfl⟩,?_⟩
  intro r hr
  exact ⟨b_step hr, f_step hr, (add_sub_cancel_right _ _).symm,
    sub_pos.mp (D_pos hr), line_gap hr⟩

theorem first_three :
    a 4 = 20/21 ∧ b 4 = 4/21 ∧ a 5 = 160/147 ∧ b 5 = 23/147 ∧
    a 6 = 5490/4557 ∧ b 6 = 607/4557 := by
  have six : b 6 = 607/4557 := by
    rw [b_next 5 (by decide), b_five]
    norm_num [P]
  exact ⟨a_four,b_four,a_five,b_five,by norm_num [a,six],six⟩

end CriticalJoin.Lines

namespace CriticalJoin.Links
set_option autoImplicit false
universe u w
variable {α : Type u} {ι : Type w}

theorem direct32 : Lower α ι 2000 1900 24 32 :=
  seed (D := 21) (z := 31) (r := 4) (by decide)
    (supply α ι (by decide)) (by decide) (by decide) (by decide)
    (by unfold Pass; decide +kernel)

theorem direct42 : Lower α ι 2000 1900 26 42 :=
  seed (D := 21) (z := 41) (r := 4) (by decide)
    (supply α ι (by decide)) (by decide) (by decide) (by decide)
    (by unfold Pass; decide +kernel)

theorem direct100 : Lower α ι 2000 1900 37 100 :=
  seed (D := 21) (z := 99) (r := 4) (by decide)
    (supply α ι (by decide)) (by decide) (by decide) (by decide)
    (by unfold Pass; decide +kernel)

theorem direct104 : Lower α ι 2000 1900 37 104 :=
  seed (D := 147) (z := 103) (r := 5) (by decide)
    (supply α ι (by decide)) (by decide) (by decide) (by decide)
    (by unfold Pass; decide +kernel)

theorem direct1023 : Lower α ι 1975 1875 75 1023 :=
  seed (D := 1000000000000) (z := 1022) (r := 52) (by decide)
    (supply α ι (by decide)) (by decide) (by decide) (by decide)
    (by unfold Pass; decide +kernel)

theorem direct3630 : Lower α ι 2000 1900 100 3630 :=
  seed (D := 1000000000000) (z := 3629) (r := 182) (by decide)
    (supply α ι (by decide)) (by decide) (by decide) (by decide)
    (by unfold Pass; decide +kernel)

theorem direct10 : Lower α ι 13 9 4 10 :=
  seed (D := 21) (z := 9) (r := 4) (by decide)
    (supply α ι (by decide)) (by decide) (by decide) (by decide)
    (by unfold Pass; decide +kernel)

theorem scales :
    Pass 21 4 13 9 4 9 ∧ ¬ Pass 21 4 13 9 4 10 ∧
    Pass 1000000000000 4 13 9 4 9 ∧ ¬ Pass 1000000000000 4 13 9 4 10 ∧
    low 1000000000000 48 = 18155122580 ∧
    rise 1975 1875 1023 25 = 3744 := by
  unfold Pass
  decide +kernel

end CriticalJoin.Links
