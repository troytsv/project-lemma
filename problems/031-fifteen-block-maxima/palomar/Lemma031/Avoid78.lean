module

public import Lemma031.Pair78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem lower_single {B : Family} (b : B ⊆ z.Q) (q : Edge) (h : q ∈ B) :
    4*((∑ p ∈ B, z.w p) - z.w q) ≤ 129*((B.card-1:ℕ):ℝ) := by
  have e := z.q_le (B.erase q) ((erase_subset _ _).trans b)
  rw [card_erase_of_mem h] at e
  rw [← add_sum_erase _ _ h]
  linarith

theorem quint_repeats {B : Family} (b : B ⊆ z.Q) :
    z.repeatCost B + 4*(∑ p ∈ B, z.w p) ≤ B.card*(129-z.delta) := by
  rw [← nsmul_eq_mul,← sum_const,mul_sum,repeatCost,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have u := z.edge_charge q (z.high_in (z.q_sub (b hq)))
  norm_num [z.q_size (b hq)] at u
  have h := sum_le_sum_of_subset_of_nonneg
    (f := fun p => (extra q p:ℝ)*z.w p)
    ((b.trans z.q_sub).trans (filter_subset _ _ : z.G ⊆ z.s))
    (fun p hp _ => z.extra_nn q p hp)
  linarith

theorem outside_four {x : Site} (n : z.F.card = deg z.F x + 4) :
    (z.F \ star z.F x).card = 4 ∧
    z.D (z.F \ star z.F x) + z.D (star z.F x) = z.D z.F ∧
    (∀ p ∈ z.F \ star z.F x, x ∉ p) := by
  have sub : star z.F x ⊆ z.F := filter_subset _ _
  refine ⟨by rw [card_sdiff_of_subset sub,n,deg,Nat.add_sub_cancel_left], sum_sdiff sub,?_⟩
  intro p hp m
  exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,m⟩)

/-- Four fours and four quints avoiding one site have to overpay for their
second meetings. This treats both the six- and seven-row stars. -/
theorem avoid {A B : Family} (a : A ⊆ z.F) (b : B ⊆ z.Q)
    (na : A.card = 4) (nb : B.card = 4) (x : Site)
    (offA : ∀ p ∈ A, x ∉ p) (offB : ∀ p ∈ B, x ∉ p)
    (small : z.D A ≤ 11) (big : 115 + z.D A ≤ ∑ q ∈ B, z.w q) : False := by
  have bg := b.trans z.q_sub
  have dis := (z.disj_parts.mono_left a).mono_right bg
  have m := z.off_moment (A := A ∪ B)
    (union_subset (a.trans (filter_subset _ _)) (bg.trans (filter_subset _ _))) x
    (by rw [card_union_of_disjoint dis,na,nb]) (by
      rw [sum_union dis,sum_congr rfl (fun p hp => z.size_F (a hp)),
          sum_congr (s₁ := B) rfl (fun p hp => z.q_size (b hp)),
          sum_const,sum_const,smul_eq_mul,smul_eq_mul,na,nb])
    (by intro p hp; exact (mem_union.mp hp).elim (offA p) (offB p))
  rw [ordered_split dis] at m
  have four : (4:ℝ) ≤ ordered A + 2*(between A B:ℝ) + ordered B := by exact_mod_cast m
  have dn := z.d_nn a
  have low (q : Edge) (h : q ∈ B) : 73/4 + z.D A ≤ z.w q := by
    have u := z.lower_single b q h
    norm_num [nb] at u
    linarith
  have costA : (73/4)*((ordered A:ℝ) + 2*between A B) ≤ 6*z.D A := by
    have e := z.between_floor A bg (73/4) (fun p hp => by linarith [low p hp])
    have h := z.four_pairs a
    have l := mul_le_mul_of_nonneg_right (show (73:ℝ)/4 ≤ 34 - z.D A by linarith)
      (Nat.cast_nonneg (α := ℝ) (ordered A))
    linarith only [z.pay A a,e,l,h]
  by_cases zero : ordered B = 0
  · rw [zero,Nat.cast_zero] at four
    linarith only [small,costA,four]
  have upper := z.quint_repeats b
  norm_num [nb] at upper
  have costB : (73/4 + z.D A)*(ordered B:ℝ) ≤ z.repeatCost B := by
    rw [mul_comm,ordered]
    simp only [Nat.cast_sum,sum_mul]
    exact sum_le_sum fun p _ => sum_le_sum fun q h =>
      mul_le_mul_of_nonneg_left (low q h) (Nat.cast_nonneg _)
  have l := le_mul_of_one_le_right dn
    (show (1:ℝ) ≤ ordered B by exact_mod_cast (show 1 ≤ ordered B by omega))
  linarith only [four,costA,upper,costB,big,small,l,z.dn]

end Stars15.Frame78
