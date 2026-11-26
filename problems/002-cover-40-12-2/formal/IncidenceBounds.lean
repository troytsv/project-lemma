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

/-- Number of ordered pairs of distinct points of H with equal incidence rows. -/
def twinPairs (B : Blocks) (H : Finset Point) : ℕ :=
  ∑ x ∈ H, ∑ y ∈ H.erase x, if row B x = row B y then 1 else 0

theorem hits_eq_iff_rows_eq {B : Blocks} {x y : Point} {k : ℕ}
    (rx : rank B x = k) (ry : rank B y = k) :
    hits B x y = k ↔ row B x = row B y := by
  constructor
  · intro h
    have ax : row B x ∩ row B y = row B x :=
      eq_of_subset_of_card_le inter_subset_left (by change rank B x ≤ hits B x y; omega)
    have ay : row B x ∩ row B y = row B y :=
      eq_of_subset_of_card_le inter_subset_right (by change rank B y ≤ hits B x y; omega)
    exact ax.symm.trans ay
  · intro e
    simpa [hits,e,rank] using ry

private theorem highRowPriced {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5)
    (x : Point) (hx : x ∈ H) (s d : ℝ) (hs : 0 ≤ s)
    (cost : ∀ e : ℕ, e ≤ 4 → ((e:ℝ)-2/3)^2 ≤ 4/9+s*e+d*(if e=4 then 1 else 0)) :
    ∑ y ∈ H, (kernel B x y)^2 ≤ 4/9*H.card + 32/3 + s*(16-spent B x (low B)) +
      d*(∑ y ∈ H.erase x, if row B x = row B y then (1:ℝ) else 0) := by
  have rx := hr x hx
  have each (y : Point) (hy : y ∈ H.erase x) :
      (kernel B x y)^2 ≤ 4/9 + s*excess B x y +
        d*(if row B x = row B y then 1 else 0) := by
    have ry := hr y (mem_of_mem_erase hy)
    have bound := emax cover x y
    have eq : excess B x y = 4 ↔ row B x = row B y := by
      rw [← hits_eq_iff_rows_eq rx ry]
      have pos := positive_hits cover x y
      unfold excess; omega
    have p := cost (excess B x y) (by omega)
    simp only [eq] at p
    rw [kform cover,rx,ry]
    convert p using 1
    push_cast
    ring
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
  nlinarith only [h,eq,mul_nonneg hs (sub_nonneg.mpr budget)]

private theorem highRowWithLow {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5)
    (x : Point) (hx : x ∈ H) :
    ∑ y ∈ H, (kernel B x y)^2 ≤ 4/9*H.card + 160/3 - 8/3*spent B x (low B) := by
  have h := highRowPriced cap cover H hr x hx (8/3) 0 (by norm_num)
    (fun e he => by simpa using CoverForty.high_pair e he)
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

private theorem twinHighMoment {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5) :
    moment B H H ≤ 4/9*(H.card : ℝ)^2 + 112/3*H.card + 4*twinPairs B H -
      5/3*(∑ x ∈ low B, spent B x H) := by
  have pair (e : ℕ) (he : e ≤ 4) :
      ((e:ℝ)-2/3)^2 ≤ 4/9+(5/3)*e+4*(if e=4 then 1 else 0) := by
    interval_cases e <;> norm_num
  have each := sum_le_sum (s := H) (fun x hx =>
    highRowPriced cap cov H hr x hx (5/3) 4 (by norm_num) pair)
  change moment B H H ≤ _ at each
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,spent_swap B (low B) H] at each
  unfold twinPairs
  push_cast
  nlinarith only [each]

/-- Weighted trace bound with the full-intersection rank-five contribution
counted separately. Both populations are actual points of the cover. -/
theorem twin_frame {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5) :
    let n : ℝ := (low B).card
    let t : ℝ := H.card
    (44/15*n + 2/3*t)^2 ≤ 14*(43/5*n + n^2/225 + 13/3*n + totalBonus B +
      2*n*t/45 + (4/9*t^2 + 112/3*t + 4*twinPairs B H)/25) := by
  dsimp only
  have lr : ∀ x ∈ low B, rank B x = 4 := fun _ h => (mem_filter.mp h).2
  obtain ⟨a,b,_⟩ := moments cap cov H hr
  have c := twinHighMoment cap cov H hr
  have fr := joint_frame_with (1/5) B (low B) H lr hr
  nlinarith only [a,b,c,fr]

/-- A low point pays twice for any intersection with a repeated high row. -/
theorem quarter_twin_frame {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5)
    (twin : ∀ y ∈ H, ∃ z ∈ H.erase y, row B y = row B z) :
    let n : ℝ := (low B).card
    let t : ℝ := H.card
    (44/15*n + 5/6*t)^2 ≤ 14*(43/5*n + n^2/225 + 13/3*n + totalBonus B +
      n*t/18 + (4/9*t^2 + 112/3*t + 4*twinPairs B H)/16) := by
  dsimp only
  have lr : ∀ x ∈ low B, rank B x = 4 := fun _ h => (mem_filter.mp h).2
  have mixed (x : Point) (hx : x ∈ low B) :
      ∑ y ∈ H, (kernel B x y)^2 ≤ H.card/9 + 4/3*spent B x H := by
    have budget := lowBudget cap cov H hr x hx
    have nonneg : 0 ≤ spent B x ((low B).erase x) := by unfold spent; positivity
    have each (y : Point) (hy : y ∈ H) :
        (kernel B x y)^2 ≤ 1/9 + 4/3*excess B x y := by
      obtain ⟨z,hz,eq⟩ := twin y hy
      have sub : ({y,z} : Finset Point) ⊆ H :=
        insert_subset hy (singleton_subset_iff.mpr (mem_of_mem_erase hz))
      have charged := sum_le_sum_of_subset_of_nonneg (f := fun z => (excess B x z : ℝ))
        sub (fun _ _ _ => Nat.cast_nonneg _)
      have ne := (mem_erase.mp hz).1
      have ez : excess B x z = excess B x y := by simp [excess,hits,← eq]
      have outside : y ∉ ({z} : Finset Point) := by simpa only [mem_singleton] using ne.symm
      simp only [sum_insert outside,sum_singleton,ez] at charged
      change _ ≤ spent B x H at charged
      have bound : excess B x y ≤ 2 := by
        have h : (excess B x y : ℝ) ≤ 5/2 := by linarith
        by_contra! bad
        have h3 : (3 : ℝ) ≤ excess B x y := by exact_mod_cast bad
        linarith
      have pair (e : ℕ) (he : e ≤ 2) :
          ((e : ℝ)-1/3)^2 ≤ 1/9 + 4/3*e := by interval_cases e <;> norm_num
      rw [kform cov,lr x hx,hr y hy]
      convert pair (excess B x y) bound using 1
      push_cast
      ring
    have h := sum_le_sum each
    simp only [spent,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at *
    linarith
  have b := sum_le_sum mixed
  change moment B (low B) H ≤ _ at b
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at b
  obtain ⟨a,_,_⟩ := moments cap cov H hr
  have c := twinHighMoment cap cov H hr
  have fr := joint_frame_with (1/4) B (low B) H lr hr
  have nonneg : 0 ≤ ∑ x ∈ low B, spent B x H := by unfold spent; positivity
  nlinarith only [a,b,c,fr,nonneg]

theorem quarter_twin_frame_21 {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5)
    (twin : ∀ y ∈ H, ∃ z ∈ H.erase y, row B y = row B z)
    (n : (low B).card = 21) (t : H.card = 18)
    (q : totalBonus B ≤ 56) (r : twinPairs B H ≤ 50) : False := by
  have f := quarter_twin_frame cap cov H hr twin
  rw [n,t] at f
  have qr : (totalBonus B : ℝ) ≤ 56 := by exact_mod_cast q
  have rr : (twinPairs B H : ℝ) ≤ 50 := by exact_mod_cast r
  norm_num at f
  linarith

theorem quarter_twin_frame_20 {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (H : Finset Point) (hr : ∀ y ∈ H, rank B y = 5)
    (twin : ∀ y ∈ H, ∃ z ∈ H.erase y, row B y = row B z)
    (n : (low B).card = 20) (t : H.card = 20)
    (q : totalBonus B ≤ 52) (r : twinPairs B H ≤ 20) : False := by
  have f := quarter_twin_frame cap cov H hr twin
  rw [n,t] at f
  have qr : (totalBonus B : ℝ) ≤ 52 := by exact_mod_cast q
  have rr : (twinPairs B H : ℝ) ≤ 20 := by exact_mod_cast r
  norm_num at f
  linarith

/-- Charging mixed incidence excess to both populations permits weight 1/5.
At every low population the mean ordered bonus per low point exceeds two. -/
theorem population_bonus_bound {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) : 2*(low B).card + (if 22 ≤ (low B).card then 14 else 0) < totalBonus B := by
  by_contra! small
  have bonusR : (totalBonus B : ℝ) ≤ 2*((low B).card:ℝ) + (if 22 ≤ (low B).card then 14 else 0) := by exact_mod_cast small
  have ⟨lo,pop⟩ := population cap cover
  have lr : ∀ x ∈ low B, rank B x = 4 := fun _ h => (mem_filter.mp h).2
  have low20 : (20:ℝ) ≤ (low B).card := by exact_mod_cast lo
  by_cases hi : (low B).card ≤ 25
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
    by_cases big : 22 ≤ (low B).card
    · simp only [big,ite_true] at bonusR
      have large : (22:ℝ) ≤ (low B).card := by exact_mod_cast big
      nlinarith [sq_nonneg (((low B).card:ℝ)-22)]
    · simp only [big,ite_false,add_zero] at bonusR
      nlinarith [sq_nonneg (((low B).card:ℝ)-20)]
  · have hr : ∀ x ∈ (∅ : Finset Point), rank B x = 5 := by simp
    obtain ⟨a,_,_⟩ := moments cap cover ∅ hr
    have f := joint_frame B (low B) ∅ lr hr
    have emptyR (S : Finset Point) : moment B S ∅ = 0 := by simp [moment]
    simp only [spent,sum_empty,sum_const_zero,card_empty,Nat.cast_zero,mul_zero,emptyR,
      add_zero,sub_zero] at a f
    have h26 : 26 ≤ (low B).card := by omega
    have r26 : (26:ℝ) ≤ (low B).card := by exact_mod_cast h26
    simp only [show 22 ≤ (low B).card by omega,ite_true] at bonusR
    nlinarith [sq_nonneg (((low B).card:ℝ)-26)]

theorem mean_bonus_gt_two {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) : 2*(low B).card < totalBonus B :=
  (Nat.le_add_right _ _).trans_lt (population_bonus_bound cap cover)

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

#print axioms twin_frame
#print axioms quarter_twin_frame_21
#print axioms quarter_twin_frame_20
#print axioms duplicate_or_fork
#print axioms mean_bonus_gt_two
#print axioms large_bonus
end
end CoverForty.Incidence
