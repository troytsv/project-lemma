import PhysicalSymbolic
import Specification

namespace IntervalChomp.Periodic.Symbolic.Semantic

/-- A physical row equation for every legal remainder at opening x. -/
def RowLaw (a k g x : Nat) (profile : Nat → Bdd) : Prop :=
  ∀ C : Set Nat, LegalSuffix a k x C →
    ((profile x).eval (assignment C) = true ↔
      ¬ ∃ y ∈ board a k x C, x ≤ y+g ∧ y ≤ x+g ∧
        (profile (min x y)).eval (assignment (suffix a k x y C)) = true)

theorem classifyPrefix {a k g cap : Nat} {profile : Nat → Bdd}
    (ha : 0 < a) (hgen : ∀ d, g < d → Generated a k d)
    (hcheck : ∀ x < cap, x ∈ Available a k → RowLaw a k g x profile)
    (hopen : ∀ x < cap, x ∈ Available a k → openingLabel a k g x profile = false) :
    ∀ x < cap, x ∈ Available a k → ∀ C : Finset Nat, LegalSuffix a k x C →
      (Losing a k (board a k x C) ↔ (profile x).eval (assignment C) = true) := by
  classical
  intro x
  induction x using Nat.strong_induction_on with
  | ind x outer =>
    intro hx xav C
    induction C using Finset.strongInduction with
    | H C inner =>
      intro hC
      have hc : ∀ d ∈ C, Gap a k d := fun d hd => (hC.1 d hd).1
      rw [bounded_losing_iff_children (legal_board_bound hgen hc),hcheck x hx xav C hC]
      have precedes (y : Nat) (hy : y ∈ board a k x C) :
          Losing a k (move a k (board a k x C) y) ↔
            (profile (min x y)).eval (assignment (suffix a k x y C)) = true := by
        have hleg := legal_suffix_of_move (y:=y) hC
        let D := (Finset.range (g+1)).filter (fun d => d ∈ suffix a k x y C)
        have he : (D : Set Nat) = suffix a k x y C := by
          ext d
          constructor
          · intro dh
            exact (Finset.mem_filter.mp dh).2
          · intro dh
            have hl : d ≤ g := by
              by_contra! hn
              exact dh.1.2 (hgen d hn)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),dh⟩
        rw [move_board hc,← he]
        rw [← he] at hleg
        by_cases hlow : y < x
        · rw [Nat.min_eq_right (by omega)] at hleg ⊢
          exact outer y hlow (by omega) hy.1 D hleg
        · have heq : x ≠ y := by
            intro h
            subst y
            rcases hy.2 with hh | ⟨d,hd,hdx⟩
            · omega
            · have := (hc d hd).1
              omega
          have hhigh : x < y := by omega
          have hss : D ⊂ C := by
            rw [← Finset.coe_ssubset, he]
            exact high_move_suffix_smaller hhigh hy
          rw [Nat.min_eq_left (by omega)] at hleg ⊢
          exact inner D hss hleg
      constructor
      · intro h hh
        obtain ⟨y,hy,_,_,hp⟩ := hh
        exact h y hy ((precedes y hy).mpr hp)
      · intro h y hy hl
        by_cases hfar : y+g < x
        · rw [far_move hgen hfar,opening_board,← full_board ha hgen] at hl
          have he := (outer y (by omega) (by omega) hy.1 (fullSuffix a k g y) (full_legal ha hgen)).mp hl
          rw [← openingLabel_spec profile] at he
          exact Bool.noConfusion (he.symm.trans (hopen y (by omega) hy.1))
        · have hu : y ≤ x+g := Nat.le_of_lt_succ (legal_board_bound hgen hc y hy)
          exact h ⟨y,hy,by omega,hu,(precedes y hy).mp hl⟩

theorem fromProfiles {a k g l u : Nat} {profile : Nat → Bdd}
    (ha : 0 < a) (hgl : g < l) (hlu : l < u)
    (hgen : ∀ d, g < d → Generated a k d)
    (hcheck : ∀ x < u+g, x ∈ Available a k → RowLaw a k g x profile)
    (hopen : ∀ x < u+g, x ∈ Available a k → openingLabel a k g x profile = false)
    (hwindow : ∀ n < g, profile (l+n) = profile (u+n)) :
    Losing a k (Available a k) := by
  have classify := classifyPrefix ha hgen hcheck hopen
  apply losing_available_of_legal_repeat hgen hgl hlu
  · intro x hx hav
    rw [← full_board ha hgen, classify x hx hav _ (full_legal ha hgen), ← openingLabel_spec profile,
      hopen x hx hav]
    decide
  · intro n hn C hc
    have avLeft : l+n ∈ Available a k := ⟨by omega,hgen _ (by omega)⟩
    have avRight : u+n ∈ Available a k := ⟨by omega,hgen _ (by omega)⟩
    have hc' : LegalSuffix a k (u+n) C := by
      have hh := (legal_suffix_shift (t:=u-l) hgen (show g < l+n by omega)).mp hc
      rwa [show l+n+(u-l)=u+n by omega] at hh
    rw [classify _ (by omega) avLeft C hc, classify _ (by omega) avRight C hc', hwindow n hn]

/-- Earlier openings and the last finite profile suffice for a first-player win. -/
theorem winsFromProfiles {a k g m : Nat} {profile : Nat → Bdd}
    (ha : 0 < a) (hk : 0 < k) (hm : m ∈ Available a k)
    (hgen : ∀ d, g < d → Generated a k d)
    (hcheck : ∀ x ≤ m, x ∈ Available a k → RowLaw a k g x profile)
    (hopen : ∀ x < m, x ∈ Available a k → openingLabel a k g x profile = false)
    (hlast : openingLabel a k g m profile = true) :
    Spec.WinsBy a k m := by
  classical
  have earlier := classifyPrefix ha hgen (cap:=m) (fun x hx => hcheck x hx.le) hopen
  have final : ∀ C : Finset Nat, LegalSuffix a k m C →
      (Losing a k (board a k m C) ↔ (profile m).eval (assignment C) = true) := by
    intro C
    induction C using Finset.strongInduction with
    | H C inner =>
      intro hC
      have hc : ∀ d ∈ C, Gap a k d := fun d hd => (hC.1 d hd).1
      rw [bounded_losing_iff_children (legal_board_bound hgen hc),
        hcheck m le_rfl hm C hC]
      have successor (y : Nat) (hy : y ∈ board a k m C) :
          Losing a k (move a k (board a k m C) y) ↔
            (profile (min m y)).eval (assignment (suffix a k m y C)) = true := by
        have hleg := legal_suffix_of_move (y:=y) hC
        let D := (Finset.range (g+1)).filter (fun d => d ∈ suffix a k m y C)
        have he : (D : Set Nat) = suffix a k m y C := by
          ext d
          constructor
          · intro dh
            exact (Finset.mem_filter.mp dh).2
          · intro dh
            have hl : d ≤ g := by
              by_contra! hn
              exact dh.1.2 (hgen d hn)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),dh⟩
        rw [move_board hc, ← he]
        rw [← he] at hleg
        by_cases hlow : y < m
        · rw [Nat.min_eq_right hlow.le] at hleg ⊢
          exact earlier y hlow hy.1 D hleg
        · have hne : y ≠ m := by
            rintro rfl
            rcases hy.2 with hh | ⟨d,hd,heq⟩
            · omega
            · have := (hc d hd).1
              omega
          have hhigh : m < y := by omega
          have hss : D ⊂ C := by
            rw [← Finset.coe_ssubset, he]
            exact high_move_suffix_smaller hhigh hy
          rw [Nat.min_eq_left hhigh.le] at hleg ⊢
          exact inner D hss hleg
      constructor
      · intro h ⟨y,hy,_,_,hp⟩
        exact h y hy ((successor y hy).mpr hp)
      · intro h y hy hl
        by_cases hfar : y+g < m
        · rw [far_move hgen hfar,opening_board,← full_board ha hgen] at hl
          have he := (earlier y (by omega) hy.1 (fullSuffix a k g y)
            (full_legal ha hgen)).mp hl
          rw [← openingLabel_spec profile] at he
          exact Bool.noConfusion (he.symm.trans (hopen y (by omega) hy.1))
        · have hu : y ≤ m+g := Nat.le_of_lt_succ (legal_board_bound hgen hc y hy)
          exact h ⟨y,hy,by omega,hu,(successor y hy).mp hl⟩
  apply (Spec.winsBy_iff_physical ha hk).mpr
  refine ⟨hm, ?_⟩
  rw [opening_board, ← full_board ha hgen]
  apply (final _ (full_legal ha hgen)).mpr
  rwa [← openingLabel_spec profile]

end IntervalChomp.Periodic.Symbolic.Semantic
