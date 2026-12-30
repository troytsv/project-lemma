import PriceLoad
import PriceNarrow

/-! Price an indexed pair group. Repeated traces retain their own sizes and weights. -/
namespace RealPrice
variable {ι : Type*} {S : Finset ι} {s : ι → ℕ} {x : ι → ℝ} {h : ℕ}

lemma Good.base (g : Good S s x h) : Good S s x 1 :=
  fun i hi => ⟨(g i hi).1, (g i hi).1.1⟩

lemma count_cost (g : Good S s x h) : 2 * (S.card : ℝ) ≤ cost S s x := by
  have p : (∑ _ ∈ S, (2 : ℝ)) ≤ ∑ i ∈ S, C (s i) (x i) :=
    Finset.sum_le_sum (fun i hi => (basic (g i hi).1).1.le)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm, cost] using p

theorem split_pair (g : Good S s x h) (hn : 2 ≤ S.card) (hm : 1/2 ≤ mass S x) :
    heavyFloor (mass S x) ≤ cost S s x := by
  classical
  unfold heavyFloor
  by_cases h3 : 3 ≤ S.card
  · have n : (3:ℝ) ≤ S.card := by exact_mod_cast h3
    linarith only [adjusted_sum g.base, n]
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
  have vi := (g i (by simp)).1
  have vj := (g j (by simp)).1
  simp [mass, cost, hij] at hm ⊢
  by_cases a : 1/4 ≤ x i
  · linarith only [load_small vi a, adjusted vj]
  · linarith only [adjusted vi, load_small vj (by linarith only [hm, a])]

theorem pair_cost (g : Good S s x h) (hm : 1/2 ≤ mass S x) :
    37/4 ≤ cost S s x ∧ (6/11 ≤ mass S x → heavyFloor (mass S x) ≤ cost S s x) := by
  by_cases hn : 2 ≤ S.card
  · have hc := split_pair g hn hm
    exact ⟨by unfold heavyFloor at hc; linarith only [hm, hc], fun _ => hc⟩
  have ho : S.card ≠ 0 := by
    intro he
    rw [Finset.card_eq_zero.mp he] at hm
    norm_num [mass] at hm
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  have v := (g i (by simp)).1
  simp only [mass, cost, Finset.sum_singleton, heavyFloor] at hm ⊢
  have hc := load_two v (by linarith only [hm])
  exact ⟨by linarith only [hm,hc], fun hx => by linarith only [hx,hc]⟩

private lemma extra {z : ℝ} (lo : 2/5 ≤ z) (hi : z ≤ 1/2) :
    lightFloor z ≤ 2 + 47*z/4 + 3/8 := by
  have ht : z*(47*z-19)/(12*(1-z)) ≤ 3/8 := by
    apply (div_le_iff₀ (show 0 < 12*(1-z) by linarith only [hi])).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ 47*z+9 by linarith only [lo])]
  unfold lightFloor
  linarith only [ht]

lemma lone_light {k : ℕ} {z : ℝ} (v : Valid k z) (lo : 2/5 ≤ z) (hi : z ≤ 1/2) :
    lightFloor z ≤ C k z := by
  have hk : (k : ℝ) < 4 := by linarith only [lo, v.2.2.2]
  have nk : k < 4 := by exact_mod_cast hk
  by_cases h3 : k = 3
  · subst k
    have hrate : (47*z-19)/(12*(1-z)) ≤ rate 3 z := by
      simp only [rate]
      exact le_max_right _ _
    have he := mul_le_mul_of_nonneg_left hrate v.2.2.1.le
    unfold lightFloor C B
    rw [mul_div_assoc z (47*z-19) (12*(1-z))]
    norm_num
    linarith only [he]
  · linarith only [two v (by omega), lo, extra lo hi]

theorem light_pair (g : Good S s x h) (lo : 2/5 ≤ mass S x) (hi : mass S x ≤ 1/2) :
    lightFloor (mass S x) ≤ cost S s x ∧ (9/20 ≤ mass S x → 4+9*mass S x ≤ cost S s x) := by
  by_cases hn : 2 ≤ S.card
  · have n : (2 : ℝ) ≤ S.card := by exact_mod_cast hn
    have hc := adjusted_sum g.base
    exact ⟨by linarith only [extra lo hi, hc, n], fun _ => by linarith only [lo,hc,n]⟩
  have ho : S.card ≠ 0 := by
    intro he
    rw [Finset.card_eq_zero.mp he] at lo
    norm_num [mass] at lo
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  have v := (g i (by simp)).1
  simp only [mass, cost, Finset.sum_singleton] at lo hi ⊢
  exact ⟨lone_light v lo hi, fun hx => by linarith only [hx, load_two v hx]⟩

end RealPrice
