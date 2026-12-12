import Result15

open Finset
namespace Stars15.Inverse

theorem mass_max :
    IsGreatest {a : ℝ | ∃ (s : Family) (w : Edge → ℝ),
      (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) ∧
      (∀ p ∈ s, 0 ≤ w p) ∧
      (∀ x : Site, (∑ p ∈ s with x ∈ p, w p) ≤ 1) ∧ (∑ p ∈ s, w p) = a}
      (27/8) := by
  constructor
  · obtain ⟨B,cap,cover⟩ := construct (v:=81) (k:=24) (by decide) (by decide) (by decide)
    obtain ⟨A,n,hi,hc,mass⟩ := physical 81 24 (by decide) B cap cover
    refine ⟨A,fun p => (n p : ℝ)/24,hi,fun _ _ => by positivity,?_,?_⟩
    · intro x
      rw [← sum_div,← Nat.cast_sum,div_le_iff₀ (by norm_num : (0:ℝ)<24),one_mul]
      exact_mod_cast hc x
    · rw [← sum_div,← Nat.cast_sum,mass]
      norm_num
  · rintro a ⟨s,w,hi,hw,cap,rfl⟩
    exact fractional s w hi hw cap

theorem Frame.row_partition {z : Model} (h : Frame z) :
    (rows z).biUnion (fun r => r) = old z ∧
    ∀ r ∈ rows z, ∀ t ∈ rows z, r ≠ t → Disjoint r t := by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨r,hr,xr⟩ := mem_biUnion.mp hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hr
      exact (mem_inter.mp xr).2
    · intro hx
      have l := h.high_load x
      rw [ite_eq_left hx] at l
      obtain ⟨q,hq⟩ := (star z.G x).nonempty_of_sum_ne_zero (f := z.w)
        (by change load z.G z.w x ≠ 0; linarith)
      obtain ⟨g,xq⟩ := mem_filter.mp hq
      exact mem_biUnion.mpr ⟨q ∩ old z,mem_image_of_mem _ g,mem_inter.mpr ⟨xq,hx⟩⟩
  · intro r hr t ht diff
    obtain ⟨q,g,rfl⟩ := mem_image.mp hr
    exact disjoint_left.mpr fun x xq xt => diff ((h.row_id q g t ht x xt).mp (mem_inter.mp xq).1)

theorem classify (s : Family) (w : Edge → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 < w p)
    (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (hm : 81 ≤ ∑ p ∈ s, w p) :
    let four := s.filter fun p => p.card = 4
    let lines := univ.filter fun i : Site => 0 < (four.filter fun p => i ∈ p).card
    let other := univ \ lines
    let high := s.filter fun p => 4 < p.card
    let classes := high.image fun p => p ∩ lines
    (∑ p ∈ s, w p) = 81 ∧ (∀ i, (∑ p ∈ s with i ∈ p, w p) = 24) ∧
    (∀ p ∈ s, 4 ≤ p.card) ∧ four.card = 9 ∧ lines.card = 12 ∧ other.card = 3 ∧
    (∀ i ∈ lines, (four.filter fun p => i ∈ p).card = 3) ∧
    (∀ p ∈ four, w p = 5) ∧
    (∀ p ∈ four, ∀ q ∈ s, p ≠ q → (p ∩ q).card = 1) ∧
    classes.card = 4 ∧ (classes.biUnion (fun r => r) = lines ∧
      ∀ r ∈ classes, ∀ t ∈ classes, r ≠ t → Disjoint r t) ∧
    (∀ r ∈ classes, r.card = 3) ∧
    (∀ q ∈ high, ∃ r ∈ classes, ∃ x ∈ other, q = r ∪ other.erase x) ∧
    (∀ r ∈ classes, (∑ q ∈ high with q ∩ lines = r, w q) = 9) ∧
    (∀ x ∈ other, (∑ q ∈ high with x ∉ q, w q) = 12) := by
  let z : Model := ⟨s,w,hi,fun p hp => (hw p hp).le,hm,hc⟩
  have h := rigidity z hw
  have rk (p : Edge) (hp : p ∈ s) : 4 ≤ p.card := by
    have lower : (∑ q ∈ s, w q) ≤ ∑ q ∈ s, ((p ∩ q).card : ℝ) * w q := by
      apply sum_le_sum
      intro q hq
      exact le_mul_of_one_le_left (hw q hq).le (by
        exact_mod_cast (show 1 ≤ (p ∩ q).card from card_pos.mpr (hi p hp q hq)))
    rw [load_sum,sum_congr rfl (fun x _ => h.tight x),sum_const,nsmul_eq_mul] at lower
    by_contra! a
    have b : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
    linarith
  exact ⟨h.mass,h.tight,rk,h.nine,h.twelve,h.outside_size,h.three,h.five,h.linear,
    h.four_rows,h.row_partition,h.row_size,h.grid,h.row_sum,h.col_sum⟩

#print axioms mass_max
#print axioms classify
end Stars15.Inverse
