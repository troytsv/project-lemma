module

public import Lemma039.LatinActualAlong
public import Lemma039.LatinActualBoth

@[expose] public section

/-! Consequences conditional only on the named signed-energy premise. -/
open LatinGrowth LatinSelect
namespace LatinActual

variable {G : ℝ}

theorem rounded_small (hg : 0 ≤ G) (supply : Producer G) : RoundedSmall := by
  intro a ha ht η he
  obtain ⟨M,q,_,_,go⟩ := along a η ha ht he
  exact project _ (fun _ h => h.1) (go G hg supply).many

theorem rounded_rate (hg : 0 ≤ G) (supply : Producer G) : RoundedRate := by
  intro a ha ht
  obtain ⟨M,q,_,_,_,go⟩ := strictly a ha ht
  have cp : 0 < constant q G := by unfold constant; positivity
  exact ⟨constant q G ^ 256, by positivity,
    project _ (fun _ h => h.2 ha) (go 1 zero_lt_one G hg supply).many⟩

theorem rounded (hg : 0 ≤ G) (supply : Producer G) : RoundedSmall ∧ RoundedRate :=
  ⟨rounded_small hg supply,rounded_rate hg supply⟩

/-- The equality case uses a tolerance-dependent support. -/
theorem equality (hg : 0 ≤ G) (supply : Producer G) (η : ℝ) (he : 0 < η) :
    Both cutoff (fun {_ _} R => score R ≤ η) := by
  have hlo : 1/2 ≤ cutoff := cutoff_between.1.le
  have hhi : cutoff < 1 := cutoff_between.2.trans (by norm_num)
  simpa only [sub_self, max_self, mul_zero, zero_add] using
    rounded_small hg supply cutoff hlo hhi η he

end LatinActual
