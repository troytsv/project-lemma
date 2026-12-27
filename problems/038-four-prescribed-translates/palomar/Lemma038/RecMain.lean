module

public import Lemma038.RecAssign
public import Lemma038.RecAxes
public import Lemma038.RecPass
public import Lemma038.JointStability

@[expose] public section

/-! Recognition by unique sums, with the full progression condition on
both finite sets. The comparison involving m₁ is for four shifts. -/
namespace AbelianFour.Stability.Recognition
open Finset AbelianTriple
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem singleton_bound (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    2*S.card ≤ (sums S T).card ∧ (singles S T).card ≤ 4*((sums S T).card-2*S.card) := by
  rw [singles_eq]
  exact ⟨uniform_floor S T ap ft n,(budgets ap ft n).1⟩

theorem outside (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (off : ¬ ∃ t a b : G, T = square t a b ∧ Axes a b) :
    S.card ≤ 5*(singles S T).card := by
  rw [singles_eq]
  by_cases rect : Rectangle T
  · apply rectangle_singletons ap ft n rect
    rintro ⟨t,a,b,h,p⟩
    exact off ⟨t,a,b,h,axes.mp p⟩
  exact separated ap ft n (separate_of_not_rectangle ft n rect)

theorem square_pass (S T : Finset G) (ap : Free S) (t a b : G)
    (sq : T = square t a b) (ax : Axes a b) :
    let R := survivors S T
    R ⊆ S ∧ (∀ x : G, x ∈ R ↔ x ∈ S ∧ ∀ i ∈ T, x+i ∉ singles S T) ∧
    (∀ x : G, x ∈ R ↔ ∃ z : G, x ∈ ({z+a,z-a,z+b,z-b} : Finset G) ∧
      ({z+a,z-a,z+b,z-b} : Finset G) ⊆ S) ∧
    S.card-R.card ≤ (singles S T).card ∧ (sums R T).card = 2*R.card ∧
    (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
    Crosses R a b ∧ QuotFree R a b := by
  intro R
  refine ⟨filter_subset _ _,fun _ => mem_survivors,?_,loss S T,?_⟩
  · intro x
    dsimp only [R]
    rw [sq,pass_eq ap t a b (axes.mpr ax)]
    exact mem_wholeCrosses
  · dsimp only [R]
    rw [sq,pass_eq ap t a b (axes.mpr ax)]
    obtain ⟨_,_,eq,g,c,q,_⟩ := canonical ap t (axes.mpr ax)
    exact ⟨eq,g,c,q⟩

/-- Both tests are strict, including on the empty board. -/
theorem trigger (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (small : 5*(singles S T).card < S.card ∨ 20*((sums S T).card - 2*S.card) < S.card) :
    let R := survivors S T
    5*(singles S T).card < S.card ∧ R.Nonempty ∧
    ∃ t a b : G, T = square t a b ∧ Axes a b ∧ R ⊆ S ∧
      S.card-R.card ≤ (singles S T).card ∧ (sums R T).card = 2*R.card ∧
      (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
      Crosses R a b ∧ QuotFree R a b := by
  have bound := (singleton_bound S T ap ft n).2
  have few : 5*(singles S T).card < S.card := by omega
  have plane : ∃ t a b : G, T = square t a b ∧ Axes a b := by
    by_contra off
    exact Nat.not_lt_of_le (outside S T ap ft n off) few
  obtain ⟨t,a,b,sq,ax⟩ := plane
  obtain ⟨sub,_,_,cost,eq,all,c,q⟩ := square_pass S T ap t a b sq ax
  exact ⟨few,card_pos.mp (by omega),t,a,b,sq,ax,sub,cost,eq,all,c,q⟩

/-- The test on the excess also applies when we know only a lower bound
on the number of shifts. No analogous widening of the singleton test. -/
theorem excess_trigger (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (small : 20*((sums S T).card-2*S.card) < S.card) :
    T.card = 4 ∧ 5*(singles S T).card < S.card ∧ (survivors S T).Nonempty ∧
      ∃ t a b : G, T = square t a b ∧ Axes a b := by
  have size : T.card = 4 := by
    by_contra no
    have := Joint.five_shifts S T ap ft (by omega)
    omega
  obtain ⟨few,live,t,a,b,sq,ax,_⟩ := trigger S T ap ft size (.inr small)
  exact ⟨size,few,live,t,a,b,sq,ax⟩

/-- This includes S = ∅ without a square hypothesis. -/
theorem no_singletons (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    (sums S T).card = 2*S.card ↔ singles S T = ∅ := by
  have h := singleton_bound S T ap ft n
  have k := (singleton_balance ap ft n).1
  rw [← singles_eq] at k
  rw [← card_eq_zero]
  omega

end AbelianFour.Stability.Recognition
