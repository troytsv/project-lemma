import PricePairs

/-! Three-point pricing when two vertices carry no singleton traces. -/
namespace RealPrice
variable {ι : Type*} {s : ι → ℕ} {x : ι → ℝ}

lemma single_cost {k : ℕ} {y : ℝ} (v : Valid k y) (lo : 1/10 ≤ y) (hi : y ≤ 7/36) :
    singleFloor y ≤ C k y := by
  have hk : (k : ℝ) < 5 := by linarith only [lo, v.2.2.2]
  have nk : k < 5 := by exact_mod_cast hk
  by_cases h4 : k = 4
  · subst k
    norm_num [singleFloor, C, B, rate]
    apply le_of_eq
    ring
  · have ht : 9*y^2/(4*(1-y)) ≤ 11*y/4 := by
      apply (div_le_iff₀ (show 0 < 4*(1-y) by linarith only [hi])).mpr
      nlinarith only [mul_nonneg v.2.2.1.le (show 0 ≤ 11-20*y by linarith only [hi])]
    unfold singleFloor
    linarith only [ht, small v (by omega)]

private lemma singleton_case {a b c : Finset ι} {k : ℕ} {y : ℝ}
    (ga : Good a s x 2) (gb : Good b s x 2) (gc : Good c s x 2)
    (v : Valid k y) (cheap : C k y < 15/4)
    (h₁ : y + mass a x + mass b x = 1)
    (h₂ : mass a x + mass c x = 1) (h₃ : mass b x + mass c x = 1) :
    111/4 ≤ C k y + cost a s x + cost b s x + cost c s x := by
  have hy := v.2.2.1
  have floor := adjusted v
  have hi : y ≤ 7/36 := by linarith only [cheap, floor]
  have ha : mass a x = (1-y)/2 := by linarith only [h₁,h₂,h₃]
  have hb : mass b x = mass a x := by linarith only [h₂,h₃]
  have hc : mass c x = 1-mass a x := by linarith only [h₂]
  have lc := pair_cost gc (by linarith only [hy,ha,hc])
  have la := light_pair ga (by linarith only [ha,hi]) (by linarith only [ha,hy])
  have lb := light_pair gb (by linarith only [ha,hi,hb]) (by linarith only [ha,hy,hb])
  rw [hb] at lb
  rw [hc] at lc
  by_cases h : 9/20 ≤ mass a x
  · linarith only [floor, hy, ha, la.2 h, lb.2 h, lc.1]
  · have hs := single_cost v (by linarith only [ha,h]) hi
    have hw := lc.2 (by linarith only [h])
    linarith only [narrow hy hi ha, hs, hw, la.1, lb.1]

lemma thin {a ab ac bc : Finset ι}
    (ga : Good a s x 1) (gu : Good ab s x 2) (gv : Good ac s x 2) (gw : Good bc s x 2)
    (cheap : cost a s x < 15/4)
    (ha : mass a x + mass ab x + mass ac x = 1)
    (hb : mass ab x + mass bc x = 1) (hc : mass ac x + mass bc x = 1) :
    111/4 ≤ cost a s x + cost ab s x + cost ac s x + cost bc s x := by
  have hn : (a.card : ℝ) < 2 := by linarith only [cheap, count_cost ga]
  have h : a.card < 2 := by exact_mod_cast hn
  by_cases he : a.card = 0
  · rw [Finset.card_eq_zero.mp he] at ha ⊢
    have hz : mass ∅ x = 0 := by simp [mass]
    have hq : cost ∅ s x = 0 := by simp [cost]
    rw [hz] at ha
    rw [hq]
    have l₁ := (pair_cost gu (by linarith only [ha,hb,hc])).1
    have l₂ := (pair_cost gv (by linarith only [ha,hb,hc])).1
    have l₃ := (pair_cost gw (by linarith only [ha,hb,hc])).1
    linarith only [l₁,l₂,l₃]
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show a.card = 1 by omega)
    have hq : cost {i} s x = C (s i) (x i) := by simp [cost]
    have hz : mass {i} x = x i := by simp [mass]
    rw [hq] at cheap ⊢
    rw [hz] at ha
    exact singleton_case gu gv gw (ga i (by simp)).1 cheap ha hb hc

end RealPrice
