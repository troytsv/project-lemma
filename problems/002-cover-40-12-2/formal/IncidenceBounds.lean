import IncidenceFrame

namespace CoverForty.Incidence
open Finset
noncomputable section

def spent (B : Blocks) (x : Point) (s : Finset Point) : ℝ :=
  ∑ y ∈ s, (excess B x y : ℝ)

private theorem spent_budget {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (x : Point) {s : Finset Point} (hx : x ∉ s) :
    spent B x s + 39 + rank B x ≤ 12*rank B x := by
  have sub : s ⊆ univ.erase x := fun y hy =>
    mem_erase.mpr ⟨fun e => hx (e ▸ hy), mem_univ _⟩
  have h := sum_le_sum_of_subset (f := excess B x) sub
  have budget := row_budget cap cover x
  have cast : (∑ y ∈ s, excess B x y) + 39 + rank B x ≤ 12 * rank B x := by omega
  unfold spent
  exact_mod_cast cast

private theorem kform {B : Blocks} (cover : L14.CoversPairs B) (x y : Point) :
    kernel B x y = (excess B x y : ℝ) + 1 - (rank B x : ℝ)*rank B y/15 := by
  have h : excess B x y + 1 = hits B x y := Nat.sub_add_cancel (positive_hits cover x y)
  simp only [kernel,← h,Nat.cast_add,Nat.cast_one]

private theorem emax {B : Blocks} (cover : L14.CoversPairs B) (x y : Point) :
    excess B x y + 1 ≤ rank B x := by
  rw [show excess B x y + 1 = hits B x y from Nat.sub_add_cancel (positive_hits cover x y)]
  exact card_le_card inter_subset_left

private theorem lowRow {B : Blocks} (cover : L14.CoversPairs B) {x : Point} (hx : x ∈ low B) :
    ∑ y ∈ low B, (kernel B x y)^2 =
      43/5 + (low B).card/225 + 13/15*spent B x ((low B).erase x) +
      ∑ y ∈ (low B).erase x, (bonus B x y : ℝ) := by
  have rx := (mem_filter.mp hx).2
  change rank B x = 4 at rx
  have each (y : Point) (hy : y ∈ (low B).erase x) : (kernel B x y)^2 =
      1/225 + 13/15*excess B x y + bonus B x y := by
    have ry : rank B y = 4 := (mem_filter.mp (mem_of_mem_erase hy)).2
    have bound := emax cover x y
    have pair := CoverForty.low_pair (excess B x y) (by omega)
    rw [kform cover,rx,ry]
    push_cast
    norm_num
    convert pair using 1
    · ring
    · simp only [bonus,Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero]; ring
  rw [← sum_erase_add (s := low B) (f := fun y => (kernel B x y)^2) hx, sum_congr rfl each,
    kernel_diag,rx]
  simp only [spent,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hc := card_erase_add_one hx
  have eq : (((low B).erase x).card : ℝ) + 1 = (low B).card := by exact_mod_cast hc
  push_cast
  linarith

private theorem mixedRow {B : Blocks} (cover : L14.CoversPairs B) (H : Finset Point)
    (hr : ∀ y ∈ H, rank B y = 5) {x : Point} (rx : rank B x = 4) :
    ∑ y ∈ H, (kernel B x y)^2 ≤ H.card/9 + 7/3*spent B x H := by
  have each (y : Point) (hy : y ∈ H) : (kernel B x y)^2 ≤ 1/9 + 7/3*excess B x y := by
    have bound := emax cover x y
    have pair := CoverForty.cross_pair (excess B x y) (by omega)
    rw [kform cover,rx,hr y hy]
    convert pair using 1; push_cast; ring
  have h := sum_le_sum each
  simp only [spent,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at *
  linarith

private theorem highRowWithLow {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5)
    (x : Point) (hx : x ∈ H) :
    ∑ y ∈ H, (kernel B x y)^2 ≤ 4/9*H.card + 160/3 - 8/3*spent B x (low B) := by
  have rx := hr x hx
  have each (y : Point) (hy : y ∈ H.erase x) :
      (kernel B x y)^2 ≤ 4/9 + 8/3*excess B x y := by
    have bound := emax cover x y
    have pair := CoverForty.high_pair (excess B x y) (by omega)
    rw [kform cover,rx,hr y (mem_of_mem_erase hy)]
    convert pair using 1; push_cast; ring
  have h := sum_le_sum each
  have outsideL : x ∉ low B := by simp [low,rx]
  have disj : Disjoint (H.erase x) (low B) := by
    apply disjoint_left.mpr
    intro y hy hyl
    have r5 := hr y (mem_of_mem_erase hy)
    have r4 : rank B y = 4 := (mem_filter.mp hyl).2
    omega
  have outside : x ∉ H.erase x ∪ low B := by simp [outsideL]
  have budget := spent_budget cap cover x outside
  rw [rx] at budget
  simp only [spent,sum_union disj,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at *
  rw [← sum_erase_add (s := H) (f := fun y => (kernel B x y)^2) hx,kernel_diag,rx]
  have eq : ((H.erase x).card : ℝ) + 1 = H.card := by exact_mod_cast card_erase_add_one hx
  push_cast at *
  linarith
private theorem highRow {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5)
    (x : Point) (hx : x ∈ H) :
    ∑ y ∈ H, (kernel B x y)^2 ≤ 4/9*H.card + 160/3 := by
  have q := highRowWithLow cap cover H hr x hx
  have p : 0 ≤ spent B x (low B) := by unfold spent; positivity
  linarith

private theorem lowBudget {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5)
    (x : Point) (hx : x ∈ low B) :
    spent B x ((low B).erase x) + spent B x H ≤ 5 := by
  have rx : rank B x = 4 := (mem_filter.mp hx).2
  have no (y : Point) (hy : y ∈ low B) : y ∉ H := by
    have ry : rank B y = 4 := (mem_filter.mp hy).2
    intro h
    have := hr y h
    omega
  have disj : Disjoint ((low B).erase x) H :=
    disjoint_left.mpr fun y hy => no y (mem_of_mem_erase hy)
  have outside : x ∉ (low B).erase x ∪ H := by simp [no x hx]
  have b := spent_budget cap cover x outside
  simp only [spent,sum_union disj,rx,Nat.cast_ofNat] at b ⊢
  linarith

private theorem moments {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5) :
    let n : ℝ := (low B).card
    let t : ℝ := H.card
    let C := ∑ x ∈ low B, spent B x H
    moment B (low B) (low B) ≤ 43/5*n+n^2/225+13/15*(5*n-C)+totalBonus B ∧
    moment B (low B) H ≤ n*t/9+7/3*C ∧
    moment B H H ≤ 4/9*t^2+160/3*t := by
  dsimp only
  have p := sum_le_sum (s := low B) (fun x hx => lowBudget cap cover H hr x hx)
  have a := sum_congr (s₁ := low B) rfl (fun x hx => lowRow cover hx)
  have b := sum_le_sum (s := low B) (fun x hx => mixedRow cover H hr ((mem_filter.mp hx).2))
  have c := sum_le_sum (s := H) (fun x hx => highRow cap cover H hr x hx)
  unfold moment totalBonus
  push_cast
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at a b c p
  constructor
  · rw [a]; nlinarith
  constructor <;> nlinarith

/-- No population-size or incidence-distribution hypotheses are needed.
A hypothetical fifteen-block cover must have more than 36 ordered bonus units. -/
theorem large_bonus {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) : 36 < totalBonus B := by
  by_contra! small
  have bonusR : (totalBonus B : ℝ) ≤ 36 := by exact_mod_cast small
  have ⟨lo,pop⟩ := population cap cover
  have lr : ∀ x ∈ low B, rank B x = 4 := fun _ h => (mem_filter.mp h).2
  by_cases hi : (low B).card ≤ 23
  · obtain ⟨H,hsub,hcard⟩ := exists_subset_card_eq (s := five B)
        (show 60-2*(low B).card ≤ (five B).card by omega)
    have hr : ∀ y ∈ H, rank B y = 5 := fun y hy => (mem_filter.mp (hsub hy)).2
    have eq : (H.card : ℝ) = 60-2*((low B).card:ℝ) := by
      have natEq : H.card + 2*(low B).card = 60 := by omega
      have realEq : (H.card:ℝ)+2*((low B).card:ℝ) = 60 := by exact_mod_cast natEq
      linarith
    obtain ⟨a,b,c⟩ := moments cap cover H hr
    have f := joint_frame B (low B) H lr hr
    rw [eq] at b c f
    apply CoverForty.closing_contradiction _ lo hi _ _ _ _ _ b c f
    linarith
  · let H : Finset Point := ∅
    have hr : ∀ x ∈ H, rank B x = 5 := by simp [H]
    obtain ⟨a,_,_⟩ := moments cap cover H hr
    have f := joint_frame B (low B) H lr hr
    simp only [H,spent,sum_empty,sum_const_zero,card_empty,Nat.cast_zero,mul_zero,
      add_zero,sub_zero] at a f
    have emptyR (S : Finset Point) : moment B S ∅ = 0 := by simp [moment]
    rw [emptyR,emptyR] at f
    have n24 : 24 ≤ (low B).card := by omega
    have n24r : (24:ℝ) ≤ (low B).card := by exact_mod_cast n24
    nlinarith [mul_nonneg (sub_nonneg.mpr n24r) (sub_nonneg.mpr n24r)]

private theorem spent_swap (B : Blocks) (L H : Finset Point) :
    ∑ x ∈ H, spent B x L = ∑ y ∈ L, spent B y H := by
  unfold spent
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [excess,hits,inter_comm]

/-- Charging mixed incidence excess to both populations permits weight 1/5.
At every low population the mean ordered bonus per low point exceeds two. -/
theorem mean_bonus_gt_two {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) : 2*(low B).card < totalBonus B := by
  by_contra! small
  have bonusR : (totalBonus B : ℝ) ≤ 2*((low B).card:ℝ) := by exact_mod_cast small
  have ⟨lo,pop⟩ := population cap cover
  have lr : ∀ x ∈ low B, rank B x = 4 := fun _ h => (mem_filter.mp h).2
  have low20 : (20:ℝ) ≤ (low B).card := by exact_mod_cast lo
  by_cases hi : (low B).card ≤ 24
  · obtain ⟨H,hsub,hcard⟩ := exists_subset_card_eq (s := five B)
        (show 60-2*(low B).card ≤ (five B).card by omega)
    have hr : ∀ y ∈ H, rank B y = 5 := fun y hy => (mem_filter.mp (hsub hy)).2
    have eq : (H.card : ℝ) = 60-2*((low B).card:ℝ) := by
      have nn : H.card + 2*(low B).card = 60 := by omega
      have rr : (H.card:ℝ)+2*((low B).card:ℝ) = 60 := by exact_mod_cast nn
      linarith
    obtain ⟨a,b,_⟩ := moments cap cover H hr
    have c := sum_le_sum (s := H) (fun x hx => highRowWithLow cap cover H hr x hx)
    change moment B H H ≤ _ at c
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,spent_swap B (low B) H] at c
    have f := joint_frame_with (1/5) B (low B) H lr hr
    rw [eq] at b c f
    have cpos : 0 ≤ ∑ x ∈ low B, spent B x H := by unfold spent; positivity
    nlinarith [sq_nonneg (((low B).card:ℝ)-20)]
  · have hr : ∀ x ∈ (∅ : Finset Point), rank B x = 5 := by simp
    obtain ⟨a,_,_⟩ := moments cap cover ∅ hr
    have f := joint_frame B (low B) ∅ lr hr
    have emptyR (S : Finset Point) : moment B S ∅ = 0 := by simp [moment]
    simp only [spent,sum_empty,sum_const_zero,card_empty,Nat.cast_zero,mul_zero,emptyR,
      add_zero,sub_zero] at a f
    have h25 : 25 ≤ (low B).card := by omega
    have r25 : (25:ℝ) ≤ (low B).card := by exact_mod_cast h25
    nlinarith [sq_nonneg (((low B).card:ℝ)-25)]

/-- A cover must contain a repeated low type or a low point with two distinct
physical low partners meeting it in three blocks. -/
theorem duplicate_or_fork {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) :
    (∃ x ∈ low B, ∃ y ∈ (low B).erase x, row B x = row B y) ∨
    ∃ x ∈ low B, ∃ y ∈ (low B).erase x, ∃ z ∈ (low B).erase x,
      y ≠ z ∧ hits B x y = 3 ∧ hits B x z = 3 := by
  by_contra! denied
  obtain ⟨nodup,nofork⟩ := denied
  have limit (x : Point) (hx : x ∈ low B) :
      ∑ y ∈ (low B).erase x, bonus B x y ≤ 2 := by
    let s := (low B).erase x
    have rx : rank B x = 4 := (mem_filter.mp hx).2
    have one (y : Point) (hy : y ∈ s) : bonus B x y = if hits B x y = 3 then 2 else 0 := by
      have ry : rank B y = 4 := (mem_filter.mp (mem_of_mem_erase hy)).2
      have lt : hits B x y < 4 := by
        by_contra! large
        have eqx : row B x ∩ row B y = row B x :=
          eq_of_subset_of_card_le inter_subset_left (by change rank B x ≤ hits B x y; omega)
        have eqy : row B x ∩ row B y = row B y :=
          eq_of_subset_of_card_le inter_subset_right (by change rank B y ≤ hits B x y; omega)
        exact nodup x hx y hy (eqx.symm.trans eqy)
      have p := positive_hits cover x y
      have cases : hits B x y = 1 ∨ hits B x y = 2 ∨ hits B x y = 3 := by omega
      rcases cases with e | e | e <;> norm_num [bonus,excess,e]
    change ∑ y ∈ s, bonus B x y ≤ 2
    rw [sum_congr rfl one,← sum_filter]
    have uniq : (s.filter (fun y => hits B x y = 3)).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      obtain ⟨hz,ez⟩ := mem_filter.mp hz
      by_contra ne
      exact nofork x hx y hy z hz ne ey ez
    simp only [sum_const,smul_eq_mul]
    omega
  have h := sum_le_sum limit
  have q := mean_bonus_gt_two cap cover
  unfold totalBonus at q
  simp only [sum_const,smul_eq_mul] at h
  omega

#print axioms duplicate_or_fork
#print axioms mean_bonus_gt_two
#print axioms large_bonus
end
end CoverForty.Incidence
