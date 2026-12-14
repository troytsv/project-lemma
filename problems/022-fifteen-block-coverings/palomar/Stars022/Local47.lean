module

public import Stars022.Physical15

@[expose] public section

-- Wide47.lean
section
/- Weighted families with capacity in the interval [93/4,24]. -/
open Finset
namespace Stars15

structure Wide where
  C : ℝ
  lo : 93 / 4 ≤ C
  up : C ≤ 24
  s : Family
  w : Edge → ℝ
  hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
  hw : ∀ p ∈ s, 0 ≤ w p
  hm : 4 * C - 15 ≤ ∑ p ∈ s, w p
  hc : ∀ x, load s w x ≤ C

namespace Wide
variable (z : Wide)
def F := z.s.filter (fun p => p.card = 4)
def G := z.s.filter (fun p => 4 < p.card)
noncomputable def D (A : Family) : ℝ := ∑ p ∈ A, (5-z.w p)
noncomputable def slack (x : Site) := z.C - load z.s z.w x
noncomputable def S : ℝ := ∑ x, z.slack x
noncomputable def highCost (A : Family) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ z.G, (extra p q : ℝ) * z.w q
noncomputable def repeatCost (A : Family) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ A, (extra p q : ℝ) * z.w q

noncomputable def delta : ℝ := (∑ p ∈ z.s, z.w p) - (4*z.C-15)
noncomputable def H : ℝ := ∑ p ∈ z.G, z.w p
noncomputable def P : ℝ := ∑ p ∈ z.G, ((p.card : ℝ)-5) * z.w p

theorem delta_nonneg : 0 ≤ z.delta := sub_nonneg.mpr z.hm

theorem in_s {p : Edge} (hp : p ∈ z.F) : p ∈ z.s := (mem_filter.mp hp).1
theorem high_in {p : Edge} (hp : p ∈ z.G) : p ∈ z.s := (mem_filter.mp hp).1
theorem size_F {p : Edge} (hp : p ∈ z.F) : p.card = 4 := (mem_filter.mp hp).2
theorem size_G {p : Edge} (hp : p ∈ z.G) : 5 ≤ p.card := (mem_filter.mp hp).2
theorem cost_nonneg (p : Edge) (hp : p ∈ z.G) : 0 ≤ ((p.card : ℝ)-5)*z.w p :=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast z.size_G hp)) (z.hw p (z.high_in hp))
theorem P_nonneg : 0 ≤ z.P := sum_nonneg z.cost_nonneg

theorem sum_over (p : Edge) :
    (∑ x ∈ p, load z.s z.w x) = ∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q := by
  simp only [load,star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

theorem load_le (p : Edge) :
    (∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q) ≤ (p.card : ℝ) * z.C := by
  rw [← z.sum_over, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => z.hc x

theorem size_ge (p : Edge) (hp : p ∈ z.s) : 4 ≤ p.card := by
  have lower : (∑ q ∈ z.s, z.w q) ≤ (p.card : ℝ) * z.C := by
    refine le_trans ?_ (z.load_le p)
    apply sum_le_sum
    intro q hq
    have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p hp q hq)
    exact le_mul_of_one_le_left (z.hw q hq) one
  by_contra! small
  have three : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  have upper := mul_le_mul_of_nonneg_right three (show 0 ≤ z.C by linarith [z.lo])
  linarith [z.hm,z.lo]

theorem disj_parts : Disjoint z.F z.G := by
  apply disjoint_left.mpr
  intro p hf hg
  have eq : p.card = 4 := (mem_filter.mp hf).2
  have gt : 4 < p.card := (mem_filter.mp hg).2
  omega

theorem all_parts : z.F ∪ z.G = z.s := by
  ext p
  simp only [F,G,mem_union,mem_filter]
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  · intro h
    have := z.size_ge p h
    by_cases eq : p.card = 4
    · exact Or.inl ⟨h,eq⟩
    · exact Or.inr ⟨h,by omega⟩

theorem sizes : z.F.card + z.G.card = z.s.card := by
  rw [← card_union_of_disjoint z.disj_parts,z.all_parts]

theorem combine (f : Edge → ℝ) :
    (∑ p ∈ z.F, f p) + (∑ p ∈ z.G, f p) = ∑ p ∈ z.s, f p := by
  rw [← sum_union z.disj_parts,z.all_parts]

theorem accounting : z.D z.F + (4*z.C-15) + z.delta = 5 * (z.F.card:ℝ) + z.H := by
  unfold D H delta
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith [z.combine z.w]

theorem balance : z.S + z.P + z.H + 4*z.delta = 60-z.C := by
  have total := z.sum_over univ
  simp only [univ_inter] at total
  rw [← z.combine] at total
  have linear : (∑ p ∈ z.F, (p.card:ℝ)*z.w p) = 4*∑ p ∈ z.F, z.w p := by
    rw [mul_sum]
    exact sum_congr rfl (fun p hp => by norm_num [z.size_F hp])
  unfold S slack P H delta
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul,card_univ,Fintype.card_fin,
    sub_mul, ← mul_sum]
  push_cast
  linarith [z.combine z.w]

theorem edge_charge (p : Edge) (hp : p ∈ z.s) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) + ((p.card:ℝ)-1)*z.w p ≤
      z.C*(p.card:ℝ)-(4*z.C-15)-z.delta := by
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
  have bound := z.load_le p
  rw [sum_congr rfl term,sum_add_distrib,sum_add_distrib] at bound
  simp only [sum_ite_eq,ite_eq_left hp] at bound
  unfold delta
  linarith

theorem weight_cap (p : Edge) (hp : p ∈ z.s) :
    ((p.card:ℝ)-1)*z.w p ≤ z.C*(p.card:ℝ)-(4*z.C-15)-z.delta :=
  le_trans (le_add_of_nonneg_left (sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) (z.edge_charge p hp)

theorem four_cap (p : Edge) (hp : p ∈ z.F) : 3*z.w p ≤ 15-z.delta := by
  have h := z.weight_cap p (z.in_s hp)
  norm_num [z.size_F hp] at h
  linarith

theorem quint_cap (p : Edge) (hp : p ∈ z.G) (r : p.card = 5) : 4*z.w p ≤ 39-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith [z.up]

theorem deficit (p : Edge) (hp : p ∈ z.F) : 0 ≤ 5 - z.w p := by
  linarith [z.four_cap p hp, z.delta_nonneg]

theorem d_nonneg : 0 ≤ z.D z.F := sum_nonneg z.deficit

theorem parts (x : Site) : load z.F z.w x + load z.G z.w x = load z.s z.w x := by
  simp only [load,star,sum_filter]
  exact z.combine _

theorem charge (p : Edge) (hp : p ∈ z.F) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) ≤ 3 * (5 - z.w p) := by
  have h := z.edge_charge p (z.in_s hp)
  norm_num [z.size_F hp] at h
  linarith [z.delta_nonneg]

theorem pay (A : Family) (sub : A ⊆ z.F) :
    z.repeatCost A + z.highCost A ≤ 3 * z.D A := by
  have sep : Disjoint A z.G := z.disj_parts.mono_left sub
  have inc : A ∪ z.G ⊆ z.s :=
    union_subset (sub.trans (filter_subset _ _)) (filter_subset _ _)
  unfold repeatCost highCost D
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_union sep]
  exact le_trans (sum_le_sum_of_subset_of_nonneg inc
    (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) (z.charge p (sub hp))

theorem petals_mem {x : Site} {p : Edge} :
    p ∈ star z.F x ↔ p ∈ z.F ∧ x ∈ p := mem_filter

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

theorem local_repeat (x : Site) (nn : ∀ p ∈ z.F, 0 ≤ 5 - z.w p)
    (small : z.D (star z.F x) ≤ 10) :
    (10 - z.D (star z.F x)) * lost z.F x ≤ z.repeatCost (star z.F x) ∧
    10 * (lost z.F x : ℝ) ≤ z.repeatCost (star z.F x) + 3 * z.D (star z.F x) := by
  let A := star z.F x
  let b (y : Site) := load A (fun p => 5-z.w p) y
  let L (y : Site) := load A z.w y
  have point (y : Site) :
      (10 - z.D A) * ((freq z.F x y - 1 : ℕ) : ℝ) ≤ (freq z.F x y : ℝ) * L y - L y ∧
      10 * ((freq z.F x y - 1 : ℕ) : ℝ) ≤ (freq z.F x y : ℝ) * L y - L y + b y := by
    let m := freq z.F x y
    have non : 0 ≤ b y := sum_nonneg fun p hp =>
      nn p (z.petals_mem.mp (mem_filter.mp hp).1).1
    have le : b y ≤ z.D A := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p hp _ => nn p (z.petals_mem.mp hp).1)
    have eq : b y = 5 * (m : ℝ) - L y := by
      unfold b L load
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    change (10-z.D A) * ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) * L y - L y ∧
      10 * ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) * L y - L y + b y
    change z.D A ≤ 10 at small
    by_cases h : m ≤ 2
    · obtain h | h | h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      all_goals constructor <;> norm_num [h] at eq ⊢ <;> linarith
    have hn : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    constructor
    · have good : 10 - z.D A ≤ L y := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right good (by linarith : 0 ≤ (m : ℝ)-1)]
    · have good : 0 ≤ 5*((m : ℝ)-1) - b y := by linarith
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
    z.C - 5 * (deg z.F x : ℝ) + z.D (star z.F x) - z.slack x := by
  have h := z.parts x
  unfold slack D deg
  rw [sum_sub_distrib, sum_const,nsmul_eq_mul]
  unfold load at *
  linarith

theorem at_six (x : Site) (six : deg z.F x = 6) :
    20 ≤ 3 * z.D (star z.F x) := by
  by_cases small : z.D (star z.F x) ≤ 10
  · have l : (4:ℝ) ≤ lost z.F x := by
      exact_mod_cast (show 4 ≤ lost z.F x by have := z.min_lost x; omega)
    linarith [(z.local_repeat x z.deficit small).2,
      z.pay (star z.F x) (filter_subset _ _),z.high_nonneg (star z.F x)]
  · linarith

theorem slack_nonneg (x : Site) : 0 ≤ z.slack x := sub_nonneg.mpr (z.hc x)
theorem slack_le (x : Site) : z.slack x ≤ z.S :=
  single_le_sum (f := z.slack) (fun i _ => z.slack_nonneg i) (mem_univ x)
theorem S_nonneg : 0 ≤ z.S := sum_nonneg fun x _ => z.slack_nonneg x
theorem local_le (x : Site) : z.D (star z.F x) ≤ z.D z.F :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => z.deficit p hp)

def Q : Family := z.G.filter (fun q => q.card = 5)
def N : Family := z.G.filter (fun q => 5 < q.card)

theorem q_sub : z.Q ⊆ z.G := filter_subset _ _
theorem n_sub : z.N ⊆ z.G := filter_subset _ _
theorem q_size {q : Edge} (h : q ∈ z.Q) : q.card = 5 := (mem_filter.mp h).2
theorem n_size {q : Edge} (h : q ∈ z.N) : 6 ≤ q.card := (mem_filter.mp h).2

theorem q_or_n {q : Edge} (h : q ∈ z.G) : q ∈ z.Q ∨ q ∈ z.N := by
  rcases eq_or_lt_of_le (z.size_G h) with e|e
  · exact Or.inl (mem_filter.mpr ⟨h,e.symm⟩)
  · exact Or.inr (mem_filter.mpr ⟨h,e⟩)

theorem disjoint_QN : Disjoint z.Q z.N := by
  apply disjoint_left.mpr
  intro p h k
  have := z.q_size h
  have := z.n_size k
  omega

theorem ranks_union : z.Q ∪ z.N = z.G := by
  apply Subset.antisymm (union_subset z.q_sub z.n_sub)
  exact fun _ hp => mem_union.mpr (z.q_or_n hp)

theorem ranks_card : z.Q.card + z.N.card = z.G.card := by
  rw [← card_union_of_disjoint z.disjoint_QN,z.ranks_union]

theorem ranks_sum {α : Type} [AddCommMonoid α] (f : Edge → α) :
    (∑ q ∈ z.Q, f q) + (∑ q ∈ z.N, f q) = ∑ q ∈ z.G, f q := by
  rw [← sum_union z.disjoint_QN,z.ranks_union]

theorem premium : (∑ q ∈ z.N, ((q.card:ℝ)-5)*z.w q) = z.P := by
  unfold P
  rw [← z.ranks_sum]
  have zero : (∑ q ∈ z.Q, ((q.card:ℝ)-5)*z.w q) = 0 :=
    sum_eq_zero (fun q hq => by norm_num [z.q_size hq])
  rw [zero,zero_add]

theorem q_bound (A : Family) (h : A ⊆ z.Q) :
    4 * (∑ q ∈ A, z.w q) ≤ (A.card:ℝ) * (39-z.delta) := by
  have hh := sum_le_sum (s := A) (fun q hq => z.quint_cap q (z.q_sub (h hq)) (z.q_size (h hq)))
  rwa [← mul_sum,sum_const,nsmul_eq_mul] at hh

theorem upper_H :
    4*(z.H-z.P) ≤ (z.Q.card:ℝ)*(39-z.delta) := by
  have le : (∑ q ∈ z.N, z.w q) ≤ z.P := by
    rw [← z.premium]
    apply sum_le_sum
    intro q hq
    have h : (6:ℝ) ≤ q.card := by exact_mod_cast z.n_size hq
    exact le_mul_of_one_le_left (z.hw q (z.high_in (z.n_sub hq))) (by linarith)
  have h : (∑ q ∈ z.Q, z.w q) + (∑ q ∈ z.N, z.w q) = z.H := z.ranks_sum z.w
  linarith [z.q_bound _ Subset.rfl]

theorem upper_const (n : ℕ) (small : z.Q.card ≤ n) :
    4*(z.H-z.P) ≤ (n:ℝ)*39 := by
  have le : (z.Q.card:ℝ) ≤ n := by exact_mod_cast small
  linarith [z.upper_H, mul_nonneg (Nat.cast_nonneg (α := ℝ) z.Q.card) z.delta_nonneg]

end Wide
end Stars15
end

-- Base47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem sext_cap (p : Edge) (hp : p ∈ z.G) (r : p.card = 6) : 5*z.w p ≤ 63-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith [z.up]

theorem d_min : z.delta * (z.F.card:ℝ) ≤ 3 * z.D z.F := by
  have h := sum_le_sum (s := z.F) (fun p hp =>
    (show z.delta ≤ 3*(5-z.w p) by linarith [z.four_cap p hp]))
  rw [sum_const,nsmul_eq_mul,← mul_sum,mul_comm] at h
  exact h

theorem total_tight (tight : ∀ i, load z.s z.w i = z.C) : z.S = 0 := by
  simp [S,slack,tight]

theorem all_quints (none : z.N.card = 0) :
    z.P = 0 ∧ (∀ q ∈ z.G, q.card = 5) ∧ (∑ q ∈ z.G, q.card) = z.G.card * 5 := by
  have empty := card_eq_zero.mp none
  have h (q : Edge) (hq : q ∈ z.G) : q.card = 5 := by
    rcases z.q_or_n hq with h|h
    · exact z.q_size h
    · simp [empty] at h
  refine ⟨?_,h,?_⟩
  · rw [← z.premium,empty,sum_empty]
  · rw [sum_congr (s₂ := z.G) (g := fun _ => 5) rfl h,sum_const,smul_eq_mul]

theorem mixed (one : z.N.card = 1) :
    ∃ q ∈ z.G, 6 ≤ q.card ∧ z.N = {q} ∧
      z.P = ((q.card:ℝ)-5)*z.w q ∧
      4*(z.H-z.w q) ≤ (z.Q.card:ℝ)*(39-z.delta) ∧
      (∑ p ∈ z.G, p.card) = z.Q.card * 5 + q.card := by
  obtain ⟨q,hq⟩ := card_eq_one.mp one
  have h : q ∈ z.N := hq.symm ▸ mem_singleton_self q
  refine ⟨q,z.n_sub h,z.n_size h,hq,?_,?_,?_⟩
  · rw [← z.premium,hq,sum_singleton]
  · have sub := z.ranks_sum z.w
    rw [hq,sum_singleton] at sub
    unfold H
    linarith [z.q_bound _ Subset.rfl]
  · rw [← z.ranks_sum,hq,sum_singleton]
    have e : (∑ p ∈ z.Q, p.card) = ∑ _p ∈ z.Q, 5 :=
      sum_congr rfl fun _ hp => z.q_size hp
    rw [e,sum_const,smul_eq_mul]

theorem other_quint (n : z.Q.card = 2) (b : Edge) (hb : z.N = {b})
    (p : Edge) (hp : p ∈ z.G) (ne : p ≠ b) :
    4*(z.H - z.w b - z.w p) ≤ 39 - z.delta := by
  have mem : p ∈ z.Q := by
    rcases z.q_or_n hp with h|h
    · exact h
    · simp [hb,ne] at h
  have low := z.q_bound (z.Q.erase p) (erase_subset _ _)
  rw [card_erase_of_mem mem,n] at low
  norm_num at low
  have sub := z.ranks_sum z.w
  rw [hb,sum_singleton] at sub
  unfold H
  linarith [add_sum_erase z.Q z.w mem]

theorem rank_upper (p : Edge) (hp : p ∈ z.G) : ((p.card:ℝ)-4)*z.w p ≤ 60-z.C-4*z.delta := by
  have low : ((p.card:ℝ)-5)*z.w p ≤ z.P := single_le_sum z.cost_nonneg hp
  have l : z.w p ≤ z.H := single_le_sum (fun q hq => z.hw q (z.high_in hq)) hp
  linarith [z.balance,z.S_nonneg]

/-- No single high edge can carry more than the bound for a six-set,
since larger sets cost at least three units of excess load per unit of weight. -/
theorem high_weight (q : Edge) (hq : q ∈ z.G) : 5*z.w q ≤ 63 := by
  have r := z.size_G hq
  obtain a|b|c : q.card = 5 ∨ q.card = 6 ∨ 7 ≤ q.card := by omega
  · linarith [z.quint_cap q hq a,z.delta_nonneg]
  · linarith [z.sext_cap q hq b,z.delta_nonneg]
  have ge : (7:ℝ) ≤ q.card := by exact_mod_cast c
  have h := mul_le_mul_of_nonneg_right ge (z.hw q (z.high_in hq))
  linarith [z.rank_upper q hq,z.delta_nonneg,z.lo]

theorem high_count : 5*z.H ≤ (z.G.card:ℝ)*63 := by
  have h := sum_le_sum z.high_weight
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h

theorem some_large (ht : 10 ≤ z.F.card) : ∃ x, 4 ≤ deg z.F x := by
  by_contra! bad
  have hi : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (z.in_s hp) q (z.in_s hq)
  have ha : ∀ p ∈ z.F, p.card = 4 := fun _ hp => z.size_F hp
  have low := sum_le_sum (s := univ) (fun x _ =>
    Nat.mul_le_mul_right (deg z.F x) (show deg z.F x ≤ 3 by have := bad x; omega))
  rw [ordered_eq _ ha hi,← mul_sum,sum_deg _ ha] at low
  nlinarith [Nat.zero_le (ordered z.F)]

theorem no_little (ht : 10 ≤ z.F.card) (sm : z.D z.F < 5/2) (sl : z.D z.F + 2*z.S < 2*z.C-40) : False := by
  obtain ⟨x,big⟩ := z.some_large ht
  have le := z.local_le x
  have cost := z.pay (star z.F x) (filter_subset _ _)
  have a := z.high_nonneg (star z.F x)
  have b := z.S_nonneg
  have c := z.slack_le x
  have nn : 0 ≤ z.D (star z.F x) := sum_nonneg fun p hp => z.deficit p (mem_filter.mp hp).1
  have rep := (z.local_repeat x z.deficit (by linarith)).1
  have zero : lost z.F x = 0 := by
    by_contra! h
    have p : (1:ℝ) ≤ lost z.F x := by exact_mod_cast (show 1 ≤ lost z.F x by omega)
    linarith [mul_le_mul_of_nonneg_left p (show 0 ≤ 10-z.D (star z.F x) by linarith)]
  have de : deg z.F x = 4 := by have := z.min_lost x; omega
  have high := z.high_lower x 2 (by omega)
  rw [z.high_load,de] at high
  norm_num [zero] at high rep
  linarith

theorem outside_five (small : z.S ≤ 11) (x : Site) (out : star z.G x = ∅) : 5 ≤ deg z.F x := by
  let L := load z.s z.w x
  have hL : 12 ≤ L := by
    have := (z.slack_le x).trans small
    unfold slack at this
    have low := z.lo
    change 12 ≤ load z.s z.w x
    linarith
  have matchL : (∑ p ∈ star z.F x, z.w p) = L := by
    have h := z.parts x
    have zero : load z.G z.w x = 0 := by simp [load,out]
    rw [zero,add_zero] at h
    exact h
  have local_cap (p : Edge) (hp : p ∈ star z.F x) : 3*z.w p ≤ L-8 := by
    obtain ⟨hf,hx⟩ := z.petals_mem.mp hp
    have ps := z.in_s hf
    have c : (p.erase x).card = 3 := by rw [card_erase_of_mem hx,z.size_F hf]
    have bound := z.load_le (p.erase x)
    rw [c] at bound
    norm_num only at bound
    have piece (q : Edge) (hq : q ∈ z.s) : z.w q - (if x ∈ q then z.w q else 0) +
        (if p = q then 3*z.w p else 0) ≤ ((p.erase x ∩ q).card : ℝ) * z.w q := by
      by_cases eq : p = q
      · subst q
        have same : p.erase x ∩ p = p.erase x := inter_eq_left.mpr (erase_subset _ _)
        norm_num [hx,same,c]
      rw [ite_eq_right eq,add_zero]
      split
      next => simp only [sub_self]; exact mul_nonneg (Nat.cast_nonneg _) (z.hw q hq)
      next miss =>
        obtain ⟨y,hy⟩ := z.hi p ps q hq
        obtain ⟨yp,yq⟩ := mem_inter.mp hy
        have yn : y ≠ x := by rintro rfl; contradiction
        have card : (1:ℝ) ≤ (p.erase x ∩ q).card := by
          exact_mod_cast (show 1 ≤ (p.erase x ∩ q).card from
            card_pos.mpr ⟨y, mem_inter.mpr ⟨mem_erase.mpr ⟨yn,yp⟩, yq⟩⟩)
        rw [sub_zero]
        exact le_mul_of_one_le_left (z.hw q hq) card
    have tot := (sum_le_sum piece).trans bound
    rw [sum_add_distrib,sum_sub_distrib,← sum_filter,sum_ite_eq,ite_eq_left ps] at tot
    change (∑ q ∈ z.s, z.w q) - L + 3*z.w p ≤ _ at tot
    linarith [z.hm,z.lo]
  have ar := sum_le_sum local_cap
  rw [← mul_sum,matchL,sum_const,nsmul_eq_mul] at ar
  by_contra! fail
  have d : ((star z.F x).card:ℝ) ≤ 4 := by
    exact_mod_cast (show (star z.F x).card ≤ 4 from (show deg z.F x ≤ 4 by omega))
  have hl : L ≤ z.C := z.hc x
  linarith [z.up,mul_le_mul_of_nonneg_right d (show 0 ≤ L-8 by linarith)]

end Stars15.Wide
end

-- Slack47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide)

/-- Subtract one compulsory meeting with each member, retaining all unused load. -/
theorem accounted (p : Edge) (hp : p ∈ z.s) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) + ((p.card:ℝ)-1)*z.w p +
      (∑ x ∈ p, z.slack x) = z.C*(p.card:ℝ)-(4*z.C-15)-z.delta := by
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
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) + z.slack x ≤ 3 * (5 - z.w p) := by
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
end Stars15.Wide
end

-- Local47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem petal_deficit (x : Site) : 0 ≤ z.D (star z.F x) :=
  sum_nonneg fun p hp => z.deficit p (mem_filter.mp hp).1

theorem total_deficit : (∑ x, z.D (star z.F x)) = 4 * z.D z.F := by
  simp only [D,star,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,z.size_F hp]
  norm_num

theorem repeat_at_least (x : Site) (small : z.D (star z.F x) ≤ 10)
    (n : ℕ) (h : n ≤ lost z.F x) :
    (10-z.D (star z.F x))*(n:ℝ) ≤ z.repeatCost (star z.F x) :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (sub_nonneg.mpr small)).trans
    (z.local_repeat x z.deficit small).1

theorem four_local (x : Site) (h : deg z.F x = 4) :
    4 ≤ z.D (star z.F x) := by
  by_contra! lt
  have slack := z.slack_nonneg x
  have price := z.pay_slack x
  have total := z.high_load x
  norm_num [h] at price total
  have rp := z.repeat_at_least x (by linarith)
  rcases (show lost z.F x = 0 ∨ lost z.F x = 1 ∨ 2 ≤ lost z.F x by omega) with a|a|a
  · have hg := z.high_lower x 2 (by omega)
    have r := rp 0 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have hg := z.high_lower x 1 (by omega)
    have r := rp 1 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have r := rp 2 a
    norm_num at r
    linarith [z.high_nonneg (star z.F x)]

theorem five_local (x : Site) (h : deg z.F x = 5) :
    53/8 ≤ z.D (star z.F x) := by
  by_contra! lt
  have slack := z.slack_nonneg x
  have price := z.pay_slack x
  have total := z.high_load x
  norm_num [h] at price total
  have rp := z.repeat_at_least x (by linarith)
  have m := z.min_lost x
  rcases (show lost z.F x = 1 ∨ lost z.F x = 2 ∨ lost z.F x = 3 ∨ 4 ≤ lost z.F x
      by omega) with a|a|a|a
  · have hg := z.high_lower x 4 (by omega)
    have r := rp 1 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have hg := z.high_lower x 3 (by omega)
    have r := rp 2 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have hg := z.high_lower x 2 (by omega)
    have r := rp 3 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have r := (z.local_repeat x z.deficit (by linarith)).2
    have a' : (4:ℝ) ≤ lost z.F x := by exact_mod_cast a
    linarith [z.high_nonneg (star z.F x)]

theorem load_floor (x : Site) (n : ℕ) (h : n ≤ deg z.F x) :
    5*(n:ℝ)-z.C ≤ z.D (star z.F x) := by
  have non : 0 ≤ load z.G z.w x := sum_nonneg fun p hp => z.hw p (z.high_in (mem_filter.mp hp).1)
  have le : (n:ℝ) ≤ deg z.F x := Nat.cast_le.mpr h
  linarith [z.high_load x,z.slack_nonneg x]

theorem from_five (x : Site) (h : 5 ≤ deg z.F x) :
    53/8 ≤ z.D (star z.F x) := by
  rcases (show deg z.F x = 5 ∨ deg z.F x = 6 ∨ 7 ≤ deg z.F x by omega) with a|a|a
  · exact z.five_local x a
  · linarith [z.at_six x a]
  · have l := z.load_floor x 7 a
    norm_num at l
    linarith [z.up]

theorem from_four (x : Site) (h : 4 ≤ deg z.F x) : 4 ≤ z.D (star z.F x) := by
  rcases h.eq_or_lt with a|a
  · exact z.four_local x a.symm
  · linarith [z.from_five x a]

theorem global_four (t : 10 ≤ z.F.card) : 4 ≤ z.D z.F := by
  obtain ⟨x,h⟩ := z.some_large t
  exact (z.from_four x h).trans (z.local_le x)

end Stars15.Wide
end
