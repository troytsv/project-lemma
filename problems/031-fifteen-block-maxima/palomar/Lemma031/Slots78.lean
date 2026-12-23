module

public import Lemma031.Weights78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

private theorem petals_size (x : Site) (p : Edge) (hp : p ∈ star z.F x) :
    ((univ.erase x) ∩ p).card = 3 := by
  obtain ⟨h,hx⟩ := z.petals_mem.mp hp
  have size := (mem_filter.mp h).2
  have eq : univ.erase x ∩ p = p.erase x := by ext; simp
  rw [eq, card_erase_of_mem hx, size]

theorem petals_sum (x : Site) (g : Edge → ℝ) :
    (∑ y ∈ univ.erase x, load (star z.F x) g y) =
      3 * ∑ p ∈ star z.F x, g p := by
  have l (y : Site) : load (star z.F x) g y = ∑ p ∈ star z.F x, if y ∈ p then g p else 0 :=
    sum_filter _ _
  simp only [l]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, z.petals_size x p hp]
  norm_num

theorem slots (x : Site) :
    (∑ y ∈ univ.erase x, freq z.F x y) = 3 * deg z.F x := by
  have h := z.petals_sum x (fun _ => 1)
  simp only [load,sum_const,nsmul_eq_mul,mul_one] at h
  unfold freq deg
  exact_mod_cast h

theorem min_lost (x : Site) : 3 * deg z.F x ≤ lost z.F x + 14 := by
  rw [← z.slots x]
  have h := sum_le_sum (s := univ.erase x) (f := freq z.F x)
    (g := fun y => (freq z.F x y - 1) + 1) (fun i _ => by omega)
  rw [sum_add_distrib] at h
  simpa [lost,Site] using h

private theorem petals_inter (x : Site) (p q : Edge) (hp : p ∈ star z.F x)
    (hq : x ∈ q) :
    (∑ y ∈ univ.erase x, if y ∈ p ∧ y ∈ q then (1 : ℕ) else 0) =
       extra p q + if p = q then 3 else 0 := by
  have hx := (z.petals_mem.mp hp).2
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have eq : (univ.erase x).filter (fun y => y ∈ p ∧ y ∈ q) = (p ∩ q).erase x := by
    ext; simp
  rw [eq,card_erase_of_mem (mem_inter.mpr ⟨hx,hq⟩)]
  by_cases h : p = q
  · subst q
    simp [extra, (mem_filter.mp (z.petals_mem.mp hp).1).2]
  · simp [extra,h]

theorem high_slots (x : Site) (q : Edge) (hq : q ∈ z.G) (hx : x ∈ q) :
    3 * deg z.F x ≤ 10 + lost z.F x + ∑ p ∈ star z.F x, extra p q := by
  have e : (∑ y ∈ univ.erase x, if y ∈ q then freq z.F x y else 0) =
      ∑ p ∈ star z.F x, extra p q := by
    calc
      _ = ∑ y ∈ univ.erase x, ∑ p ∈ star z.F x, if y ∈ p ∧ y ∈ q then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro y _
        by_cases hy : y ∈ q <;> simp [hy, freq,deg,star]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        have ne : p ≠ q := by
          intro he
          subst q
          have := (mem_filter.mp hq).2
          have := (mem_filter.mp (z.petals_mem.mp hp).1).2
          omega
        rw [z.petals_inter x p q hp hx,ite_eq_right ne,add_zero]
  have count : (∑ y ∈ univ.erase x, if y ∈ q then 0 else (1 : ℕ)) ≤ 10 := by
    have eqn (y : Site) : (if y ∈ q then 0 else (1 : ℕ)) = if y ∉ q then 1 else 0 := by simp
    simp only [eqn]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have eq : (univ.erase x).filter (fun y => y ∉ q) = univ \ q := by
      ext i
      simp only [mem_filter,mem_erase,mem_univ,mem_sdiff]
      by_cases hi : i = x <;> simp [hi,hx]
    rw [eq,card_sdiff_of_subset (subset_univ q),card_univ,Fintype.card_fin]
    have := (mem_filter.mp hq).2
    omega
  have h := sum_le_sum (s := univ.erase x) (f := freq z.F x)
    (g := fun y => (if y ∈ q then 0 else 1) + (freq z.F x y - 1) +
        (if y ∈ q then freq z.F x y else 0)) (fun y _ => by split <;> omega)
  rw [sum_add_distrib,sum_add_distrib,e,z.slots] at h
  unfold lost
  omega

theorem weighted_slots (x : Site) :
    (∑ y ∈ univ.erase x, (freq z.F x y : ℝ) * load (star z.F x) z.w y) =
      z.repeatCost (star z.F x) + 3 * ∑ p ∈ star z.F x, z.w p := by
  let A := star z.F x
  have point (y : Site) : (freq z.F x y : ℝ) * load A z.w y =
      ∑ p ∈ A, ∑ q ∈ A, if y ∈ p ∧ y ∈ q then z.w q else 0 := by
    have e (p : Edge) : (∑ q ∈ A, if y ∈ p ∧ y ∈ q then z.w q else 0) =
        if y ∈ p then load A z.w y else 0 := by
      by_cases h : y ∈ p <;> simp [h,load,star,sum_filter]
    simp only [e,← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  change (∑ y ∈ univ.erase x, (freq z.F x y : ℝ) * load A z.w y) = z.repeatCost A + 3 * ∑ p ∈ A, z.w p
  simp only [point]
  rw [sum_comm]
  unfold repeatCost
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  have diag : (∑ q ∈ A, if p = q then 3 * z.w q else 0) = 3 * z.w p := by simp [hp]
  rw [← diag,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have freqeq := z.petals_inter x p q hp (z.petals_mem.mp hq).2
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at freqeq
  rw [← sum_filter,sum_const,nsmul_eq_mul, freqeq]
  by_cases h : p = q <;> simp [h,add_mul]

theorem local_repeat (x : Site) (nn : ∀ p ∈ z.F, 0 ≤ 17 - z.w p)
    (small : z.D (star z.F x) ≤ 34) :
    (34 - z.D (star z.F x)) * lost z.F x ≤ z.repeatCost (star z.F x) ∧
    34 * (lost z.F x : ℝ) ≤ z.repeatCost (star z.F x) + 3 * z.D (star z.F x) := by
  let A := star z.F x
  let b (y : Site) := load A (fun p => 17-z.w p) y
  let L (y : Site) := load A z.w y
  have point (y : Site) :
      (34 - z.D A) * ((freq z.F x y - 1 : ℕ) : ℝ) ≤ (freq z.F x y : ℝ) * L y - L y ∧
      34 * ((freq z.F x y - 1 : ℕ) : ℝ) ≤ (freq z.F x y : ℝ) * L y - L y + b y := by
    let m := freq z.F x y
    have non : 0 ≤ b y := sum_nonneg fun p hp =>
      nn p (z.petals_mem.mp (mem_filter.mp hp).1).1
    have le : b y ≤ z.D A := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p hp _ => nn p (z.petals_mem.mp hp).1)
    have eq : b y = 17 * (m : ℝ) - L y := by
      unfold b L load
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    change (34-z.D A) * ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) * L y - L y ∧
      34 * ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) * L y - L y + b y
    change z.D A ≤ 34 at small
    by_cases h : m ≤ 2
    · obtain h | h | h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      all_goals constructor <;> norm_num [h] at eq ⊢ <;> linarith
    have hn : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    constructor
    · have good : 34 - z.D A ≤ L y := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right good (by linarith : 0 ≤ (m : ℝ)-1)]
    · have good : 0 ≤ 17*((m : ℝ)-1) - b y := by linarith
      nlinarith only [eq,congrArg (fun a => (m : ℝ)*a) eq,
        mul_nonneg (by linarith : 0 ≤ (m : ℝ)-2) good]
  have first := sum_le_sum (s := univ.erase x) (fun y _ => (point y).1)
  have second := sum_le_sum (s := univ.erase x) (fun y _ => (point y).2)
  unfold lost
  simp only [L,b,A,← mul_sum, sum_add_distrib, sum_sub_distrib, z.petals_sum,
    z.weighted_slots, ← Nat.cast_sum] at first second
  unfold D at *
  simp only [sum_sub_distrib] at first ⊢
  constructor <;> linarith
theorem high_nonneg (A : Family) : 0 ≤ z.highCost A :=
  sum_nonneg fun _ _ => sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)

theorem high_total (x : Site) : z.highCost (star z.F x) ≤ z.highCost z.F :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)

theorem high_lower (x : Site) (c : ℕ) (hc : c + 10 + lost z.F x ≤ 3 * deg z.F x) :
    (c : ℝ) * load z.G z.w x ≤ z.highCost (star z.F x) := by
  unfold highCost
  rw [sum_comm]
  change (c : ℝ) * (∑ q ∈ z.G.filter (fun q => x ∈ q), z.w q) ≤ _
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro q hq
  rw [← sum_mul,← Nat.cast_sum]
  have hq0 := z.hw q (mem_filter.mp hq).1
  split
  next hx =>
    apply mul_le_mul_of_nonneg_right _ hq0
    exact_mod_cast (show c ≤ ∑ p ∈ star z.F x, extra p q by
      have := z.high_slots x q hq hx
      omega)
  next => simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) (∑ p ∈ star z.F x, extra p q)) hq0

theorem high_load (x : Site) : load z.G z.w x =
    (78:ℝ) - 17 * (deg z.F x : ℝ) + z.D (star z.F x) - z.slack x := by
  have h := z.parts x
  unfold slack D deg
  rw [sum_sub_distrib, sum_const,nsmul_eq_mul]
  unfold load at *
  linarith

/-- Subtract one compulsory meeting with each member, retaining all unused load. -/
theorem accounted (p : Edge) (hp : p ∈ z.s) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) + ((p.card:ℝ)-1)*z.w p +
      (∑ x ∈ p, z.slack x) = (78:ℝ)*(p.card:ℝ)-261-z.delta := by
  have term (q : Edge) (hq : q ∈ z.s) :
      ((p ∩ q).card : ℝ) * z.w q =
        (extra p q : ℝ) * z.w q + z.w q + (if p = q then ((p.card:ℝ)-1)*z.w p else 0) := by
    by_cases same : p = q
    · subst q
      simp [extra]
      ring
    · have pos : 1 ≤ (p ∩ q).card := card_pos.mpr (z.hi p hp q hq)
      rw [extra,ite_eq_right same,ite_eq_right same,Nat.cast_sub pos,Nat.cast_one]
      ring
  have h := z.sum_over p
  rw [sum_congr rfl term,sum_add_distrib,sum_add_distrib] at h
  simp only [sum_ite_eq,ite_eq_left hp] at h
  unfold slack delta
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,h]
  ring

theorem charge_slack (x : Site) (p : Edge) (hp : p ∈ star z.F x) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) + z.slack x ≤ 3 * (17 - z.w p) := by
  obtain ⟨f,hx⟩ := z.petals_mem.mp hp
  have lo : z.slack x ≤ ∑ y ∈ p, z.slack y :=
    single_le_sum (f := z.slack) (fun i _ => z.slack_nonneg i) hx
  have h := z.accounted p (z.in_s f)
  norm_num [z.size_F f] at h
  linarith [z.delta_nonneg]

theorem pay_slack (x : Site) :
    z.repeatCost (star z.F x) + z.highCost (star z.F x) +
      (deg z.F x : ℝ)*z.slack x ≤ 3*z.D (star z.F x) := by
  have sub : star z.F x ⊆ z.F := filter_subset _ _
  have sep := z.disj_parts.mono_left sub
  have inc : star z.F x ∪ z.G ⊆ z.s :=
    union_subset (sub.trans (filter_subset _ _)) (filter_subset _ _)
  unfold repeatCost highCost D deg
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_union sep]
  exact le_trans (add_le_add (sum_le_sum_of_subset_of_nonneg inc
    (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) le_rfl) (z.charge_slack x p hp)
theorem petal_deficit (x : Site) : 0 ≤ z.D (star z.F x) :=
  sum_nonneg fun p hp => z.deficit p (mem_filter.mp hp).1

theorem total_deficit : (∑ x, z.D (star z.F x)) = 4 * z.D z.F := by
  simp only [D,star,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,z.size_F hp]
  norm_num

theorem repeat_at_least (x : Site) (small : z.D (star z.F x) ≤ 34)
    (n : ℕ) (h : n ≤ lost z.F x) :
    (34-z.D (star z.F x))*(n:ℝ) ≤ z.repeatCost (star z.F x) :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (sub_nonneg.mpr small)).trans
    (z.local_repeat x z.deficit small).1
end Stars15.Frame78
