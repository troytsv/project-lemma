import PriceThin

/-! Local three-label restriction. Each group is counted with its own tags.
For actual traces use the six groups given by their exact images. -/
namespace RealPrice
variable {ι : Type*} {s : ι → ℕ} {x : ι → ℝ}

lemma unit_three {a u v : Finset ι}
    (ga : Good a s x 1) (gu : Good u s x 2) (gv : Good v s x 2)
    (ha : mass a x + mass u x + mass v x = 1) :
    69/4 ≤ cost a s x + cost u s x + cost v s x := by
  let t := (a.disjSum u).disjSum v
  let sz := Sum.elim (Sum.elim s s) s
  let wt := Sum.elim (Sum.elim x x) x
  have g : Good t sz wt 1 := by
    intro i hi
    rcases i with (i|i)|i
    · exact ga i (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hi))
    · exact gu.base i (Finset.inr_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hi))
    · exact gv.base i (Finset.inr_mem_disjSum.mp hi)
  have hw : mass t wt = 1 := by
    simpa [mass,t,wt,Finset.sum_disjSum] using ha
  simpa [cost,t,sz,wt,Finset.sum_disjSum] using unit_cost g hw

/-- Exact loads on three labels, and no triple trace. The three singleton
groups and the three pair groups may have arbitrary lengths, including zero. -/
theorem triangle {a b c ab ac bc : Finset ι} {s : ι → ℕ} {x : ι → ℝ}
    (ga : Good a s x 1) (gb : Good b s x 1) (gc : Good c s x 1)
    (gu : Good ab s x 2) (gv : Good ac s x 2) (gw : Good bc s x 2)
    (ha : mass a x + mass ab x + mass ac x = 1)
    (hb : mass b x + mass ab x + mass bc x = 1)
    (hc : mass c x + mass ac x + mass bc x = 1) :
    111/4 ≤ cost a s x + cost b s x + cost c s x +
      cost ab s x + cost ac s x + cost bc s x := by
  by_cases pricey : 15/4 ≤ cost a s x + cost b s x + cost c s x
  · linarith only [pricey, unit_three ga gu gv ha, unit_three gb gu gw hb,
      unit_three gc gv gw hc]
  have hn : ((a.card + b.card + c.card : ℕ) : ℝ) < 2 := by
    rw [Nat.cast_add, Nat.cast_add]
    linarith only [pricey, count_cost ga, count_cost gb, count_cost gc]
  have nc : a.card + b.card + c.card < 2 := by exact_mod_cast hn
  have hs : b = ∅ ∧ c = ∅ ∨ a = ∅ ∧ c = ∅ ∨ a = ∅ ∧ b = ∅ := by
    simp only [← Finset.card_eq_zero]
    omega
  have hq : cost ∅ s x = 0 := by simp [cost]
  have hz : mass ∅ x = 0 := by simp [mass]
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hh := thin ga gu gv gw (by linarith only [pricey,hq]) ha
      (by linarith only [hb,hz]) (by linarith only [hc,hz])
    linarith only [hh,hq]
  · have hh := thin gb gu gw gv (by linarith only [pricey,hq]) hb
      (by linarith only [ha,hz]) (by linarith only [hc,hz])
    linarith only [hh,hq]
  · have hh := thin gc gv gw gu (by linarith only [pricey,hq]) hc
      (by linarith only [ha,hz]) (by linarith only [hb,hz])
    linarith only [hh,hq]

end RealPrice
