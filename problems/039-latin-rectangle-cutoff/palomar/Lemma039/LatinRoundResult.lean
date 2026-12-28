module

public import Lemma039.LatinRoundProducer
public import Lemma039.LatinActualResult

@[expose] public section

/-! Both end widths refer to real Latin rectangles, and each pair comes
    from a single parent. No signed estimate is left as a hypothesis. -/
open LatinGrowth LatinSelect LatinRectangle
namespace LatinRound

theorem rounded : LatinActual.RoundedSmall ∧ LatinActual.RoundedRate :=
  LatinActual.rounded (by positivity) producer

theorem small : LatinActual.RoundedSmall := rounded.1

theorem rate : LatinActual.RoundedRate := rounded.2

theorem endpoint (η : ℝ) (he : 0 < η) :
    LatinActual.Both cutoff (fun {_ _} R => score R ≤ η) :=
  LatinActual.equality (by positivity) producer η he

/-- At the threshold the retained configuration still has a positive alias price. -/
theorem endpoint_arrays (η : ℝ) (he : 0 < η) :
    ∃ M q : ℕ, 2 ≤ M ∧ 2 ≤ q ∧
      LatinActual.Along cutoff η ((2:ℝ)^20) M q := by
  have hi : cutoff < 1 := cutoff_between.2.trans (by norm_num)
  obtain ⟨M,q,hM,hq,get⟩ := LatinActual.along cutoff η cutoff_between.1.le hi he
  exact ⟨M,q,hM,hq,get _ (by positivity) producer⟩

/-- A single K suffices for both prescriptions and every tolerance.
    Its power inequality is only asserted strictly above the threshold. -/
theorem paired (a : ℝ) (ha : cutoff ≤ a) (hi : a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η →
      LatinActual.Both a (fun {_ n} R =>
        score R ≤ η ∧ (cutoff < a → (n:ℝ) * score R ^ 256 ≤ K)) := by
  rcases ha.eq_or_lt with rfl | above
  · refine ⟨1,zero_lt_one,?_⟩
    intro η he A
    obtain ⟨k,hk,s,t,lo,ord,gap,hf,hc,ef,ec,F,C,hF,hC⟩ := endpoint η he A
    exact ⟨k,hk,s,t,lo,ord,gap,hf,hc,ef,ec,F,C,
        ⟨hF,fun h => False.elim (lt_irrefl _ h)⟩,
        ⟨hC,fun h => False.elim (lt_irrefl _ h)⟩⟩
  · obtain ⟨M,q,_,_,_,go⟩ := LatinActual.strictly a above hi
    have hpos : 0 < constant q ((2:ℝ)^20) := by unfold constant; positivity
    refine ⟨constant q ((2:ℝ)^20) ^ 256, by positivity, ?_⟩
    intro η he
    have seq := (go η he _ (by positivity) producer).many
    refine LatinActual.project _ ?_ seq
    intro k n R h
    refine ⟨?_,h.2⟩
    simpa only [max_eq_right (sub_nonpos.mpr above.le), mul_zero, zero_add] using h.1

end LatinRound
