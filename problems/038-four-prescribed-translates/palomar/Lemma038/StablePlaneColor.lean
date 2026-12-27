module

public import Lemma038.FourShape

@[expose] public section

namespace AbelianFour.Stability

private abbrev Mixed (a b c : Prop) : Prop :=
  (a → b → c → False) ∧ (¬ a → ¬ b → ¬ c → False)

private theorem backwards {a b c : Prop} (h : Mixed a b c) : Mixed c b a :=
  ⟨fun z y x => h.1 x y z, fun z y x => h.2 x y z⟩

/-- Read the nine colors from either end, with the center and its successor red. -/
private theorem force_colors {a b c d e f g h i : Prop} (he : e) (hf : f)
    (mdef : Mixed d e f) (efg : Mixed e f g) (adg : Mixed a d g) (aei : Mixed a e i)
    (ghi : Mixed g h i) (beh : Mixed b e h) (bcd : Mixed b c d) (ace : Mixed a c e) :
    False := by
  have nd : ¬ d := fun hd => mdef.1 hd he hf
  have ng : ¬ g := efg.1 he hf
  have ha : a := Classical.byContradiction fun na => adg.2 na nd ng
  have ni : ¬ i := aei.1 ha he
  have hh : h := Classical.byContradiction fun nh => ghi.2 ng nh ni
  have nb : ¬ b := fun hb => beh.1 hb he hh
  have hc : c := Classical.byContradiction fun nc => bcd.2 nb nc nd
  exact ace.1 ha hc he

theorem nine_colors (p : ℕ → Prop) :
    ∃ i d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ i+d+d ≤ 8 ∧ (p i ↔ p (i+d)) ∧ (p (i+d) ↔ p (i+d+d)) := by
  apply Classical.byContradiction
  intro bad
  let q (i : ℕ) := p i ↔ p 4
  have blue (i : ℕ) (h : ¬ q i) : p i ↔ ¬ p 4 := by
    by_cases c : p 4 <;> simpa [q, c] using h
  have mix (i d : ℕ) (b : 1 ≤ d ∧ d ≤ 4 ∧ i+d+d ≤ 8) :
      Mixed (q i) (q (i+d)) (q (i+d+d)) := by
    constructor
    · intro x y z
      exact bad ⟨i, d, b.1, b.2.1, b.2.2, Iff.trans x (Iff.symm y), Iff.trans y (Iff.symm z)⟩
    · intro x y z
      exact bad ⟨i, d, b.1, b.2.1, b.2.2, (blue _ x).trans (blue _ y).symm,
        (blue _ y).trans (blue _ z).symm⟩
  have h4 : q 4 := Iff.rfl
  by_cases h5 : q 5
  · exact force_colors h4 h5 (mix 3 1 (by decide)) (mix 4 1 (by decide))
      (mix 0 3 (by decide)) (mix 0 4 (by decide)) (mix 6 1 (by decide))
      (mix 1 3 (by decide)) (mix 1 1 (by decide)) (mix 0 2 (by decide))
  by_cases h3 : q 3
  · exact force_colors h4 h3 (backwards (mix 3 1 (by decide))) (backwards (mix 2 1 (by decide)))
      (backwards (mix 2 3 (by decide))) (backwards (mix 0 4 (by decide)))
      (backwards (mix 0 1 (by decide))) (backwards (mix 1 3 (by decide)))
      (backwards (mix 5 1 (by decide))) (backwards (mix 4 2 (by decide)))
  have h1 : q 1 := Classical.byContradiction fun n => (mix 1 2 (by decide)).2 n h3 h5
  have h7 : q 7 := Classical.byContradiction fun n => (mix 3 2 (by decide)).2 h3 h5 n
  exact (mix 1 3 (by decide)).1 h1 h4 h7

end AbelianFour.Stability
