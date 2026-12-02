import Chomp
import Mathlib.Data.Finset.Card

namespace IntervalChomp.Spec

/-- Membership witnessed by a sum of finitely many allowed generators. -/
def Sums (a k x : ℕ) : Prop :=
  ∃ coins : List ℕ, (∀ g ∈ coins, a ≤ g ∧ g ≤ a + k) ∧ coins.sum = x

theorem sums_iff_generated {a k x : ℕ} : Sums a k x ↔ Generated a k x := by
  constructor
  · rintro ⟨coins, bounds, rfl⟩
    induction coins with
    | nil => exact Generated.zero
    | cons g coins ih =>
      have hg := bounds g (by simp)
      have htail : Generated a k coins.sum := ih (fun c hc => bounds c (by simp [hc]))
      simpa [Nat.add_comm] using Generated.step htail hg.1 hg.2
  · intro hx
    induction hx with
    | zero => exact ⟨[], by simp, rfl⟩
    | @step x g _ hg hG ih =>
      obtain ⟨coins, bounds, rfl⟩ := ih
      refine ⟨g :: coins, ?_, by simp [Nat.add_comm]⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨hg, hG⟩
      · exact bounds c hc

def initial (a k : ℕ) : Set ℕ := {x | 0 < x ∧ Sums a k x}

/-- Exclude a point precisely when it can be reached from the chosen move by
adding a sum of generators. -/
def delete (a k : ℕ) (s : Set ℕ) (m : ℕ) : Set ℕ :=
  {x ∈ s | ¬ ∃ d, Sums a k d ∧ x = m + d}

theorem initial_eq (a k : ℕ) : initial a k = Available a k := by
  ext x
  simp [initial, Available, sums_iff_generated]

theorem delete_eq (a k : ℕ) (s : Set ℕ) (m : ℕ) : delete a k s m = move a k s m := by
  ext x
  change (x ∈ s ∧ ¬ (∃ d, Sums a k d ∧ x = m + d)) ↔
    (x ∈ s ∧ ¬ (m ≤ x ∧ Generated a k (x - m)))
  simp only [sums_iff_generated]
  have heq : (∃ d, Generated a k d ∧ x = m + d) ↔
      m ≤ x ∧ Generated a k (x - m) := by
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨by omega, by simpa using hd⟩
    · rintro ⟨hx, hd⟩
      exact ⟨x - m, hd, by omega⟩
  rw [heq]

/-- At most n opponent turns suffice for this losing-position strategy. -/
def Defeated (a k : ℕ) : ℕ → Set ℕ → Prop
  | 0, s => ∀ m, m ∉ s
  | n+1, s => ∀ m ∈ s, ∃ r ∈ delete a k s m,
      Defeated a k n (delete a k (delete a k s m) r)

theorem defeated_implies_losing {a k n : ℕ} {s : Set ℕ} (h : Defeated a k n s) :
    Losing a k s := by
  induction n generalizing s with
  | zero =>
    exact Losing.intro (fun m hm => (h m hm).elim)
  | succ n ih =>
    apply Losing.intro
    intro m hm
    obtain ⟨r, hr, hnext⟩ := h m hm
    rw [delete_eq, delete_eq] at hnext
    exact ⟨r, by simpa only [delete_eq] using hr, ih hnext⟩

private theorem losing_replies {a k : ℕ} {s : Set ℕ}
    (h : Losing a k s) {m : ℕ} (hm : m ∈ s) :
    ∃ r ∈ move a k s m, Losing a k (move a k (move a k s m) r) := by
  cases h with
  | step all =>
    cases all m hm with
    | choose r hr hn => exact ⟨r, hr, hn⟩

theorem finite_losing_implies_defeated {a k : ℕ} (n : ℕ) (f : Finset ℕ)
    (hcard : f.card ≤ n) (hl : Losing a k (f : Set ℕ)) :
    Defeated a k n (f : Set ℕ) := by
  classical
  induction n generalizing f with
  | zero =>
    intro m hm
    have hEmpty : f = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hEmpty] at hm
  | succ n ih =>
    intro m hm
    obtain ⟨r, hr, hn⟩ := losing_replies hl hm
    refine ⟨r, by simpa only [delete_eq] using hr, ?_⟩
    rw [delete_eq, delete_eq]
    let next := move a k (move a k (f : Set ℕ) m) r
    let g := f.filter (fun y => y ∈ next)
    have hEq : (g : Set ℕ) = next := by
      ext y
      constructor
      · intro hy
        exact (Finset.mem_filter.mp hy).2
      · intro hy
        have hyf : y ∈ f := (move_mem_iff.mp (move_mem_iff.mp hy).1).1
        exact Finset.mem_filter.mpr ⟨hyf, hy⟩
    have hstrict : g ⊂ f := by
      refine (Finset.ssubset_iff_subset_ne).2 ⟨Finset.filter_subset _ _, ?_⟩
      intro eq
      have hmem : m ∈ next := by rw [← hEq, eq]; exact hm
      exact (move_mem_iff.mp (move_mem_iff.mp hmem).1).2 ⟨le_rfl, by simp [Generated.zero]⟩
    have hlt := Finset.card_lt_card hstrict
    change Defeated a k n next
    rw [← hEq]
    exact ih g (by omega) (hEq.symm ▸ hn)

/-- Independent statement of a specified winning opening. -/
def WinsBy (a k m : ℕ) : Prop :=
  m ∈ initial a k ∧ ∃ n, Defeated a k n (delete a k (initial a k) m)

theorem winsBy_iff_physical {a k m : ℕ} (ha : 0 < a) (hk : 0 < k) :
    WinsBy a k m ↔ m ∈ Available a k ∧ Losing a k (move a k (Available a k) m) := by
  unfold WinsBy
  rw [initial_eq, delete_eq]
  constructor
  · rintro ⟨hm, n, h⟩
    exact ⟨hm, defeated_implies_losing h⟩
  · rintro ⟨hm, hl⟩
    classical
    let s := move a k (Available a k) m
    let f := (Finset.range (m + a*a)).filter (fun y => y ∈ s)
    have hEq : (f : Set ℕ) = s := by
      ext y
      simp only [f, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun hy => ⟨move_bounded ha hk hy, hy⟩⟩
    refine ⟨hm, f.card, ?_⟩
    change Defeated a k f.card s
    rw [← hEq]
    exact finite_losing_implies_defeated _ f le_rfl (hEq.symm ▸ hl)

/-- Every first move can be answered with a move to a finite losing position. -/
def SecondWins (a k : ℕ) : Prop :=
  ∀ m ∈ initial a k, ∃ r ∈ delete a k (initial a k) m,
    ∃ n, Defeated a k n (delete a k (delete a k (initial a k) m) r)

theorem secondWins_of_losing {a k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (h : Losing a k (Available a k)) : SecondWins a k := by
  classical
  intro m hm
  rw [initial_eq] at hm ⊢
  simp only [delete_eq]
  cases h with
  | step replies =>
    cases replies m hm with
    | choose r hr hl =>
      let s := move a k (move a k (Available a k) m) r
      let f := (Finset.range (r + a*a)).filter (fun y => y ∈ s)
      have he : (f : Set ℕ) = s := by
        ext y
        simp only [f, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨And.right, fun hy => ⟨move_bounded ha hk hy, hy⟩⟩
      refine ⟨r, hr, f.card, ?_⟩
      change Defeated a k f.card s
      rw [← he]
      exact finite_losing_implies_defeated _ f le_rfl (he.symm ▸ hl)

end IntervalChomp.Spec
