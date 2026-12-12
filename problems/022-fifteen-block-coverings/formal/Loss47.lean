import LossPair47

open Finset
namespace Stars15.Wide
namespace Loss

private theorem pair_weight (z : Wide) {a b : Edge} (ha : a ∈ z.F)
    (hb : b ∈ z.F) (ne : a ≠ b) (tr : 3 ≤ (a ∩ b).card) :
    2*z.w b ≤ 3*(5-z.w a) := by
  have lb : 2 ≤ extra a b := by rw [extra,ite_eq_right ne]; omega
  have qs := z.in_s hb
  refine le_trans ?_ (z.charge a ha)
  exact (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ extra a b by exact_mod_cast lb)
    (z.hw b qs)).trans (single_le_sum (f := fun t => (extra a t : ℝ)*z.w t)
      (fun t ht => mul_nonneg (Nat.cast_nonneg _) (z.hw t ht)) qs)

private theorem pair_cost (z : Wide) {a b : Edge} (ha : a ∈ z.F)
    (hb : b ∈ z.F) (ne : a ≠ b) (tr : 3 ≤ (a ∩ b).card) :
    4 ≤ (5-z.w a)+(5-z.w b) := by
  linarith only [pair_weight z ha hb ne tr,
    pair_weight z hb ha ne.symm (by rw [inter_comm]; exact tr)]

/-- If two degree-four sites lie outside a triple, the four remaining ordered
units have to be entirely on rows common to both stars. This forces a second
triple with neither row in the original pair. -/
theorem outside_pair (z : Wide) (limit : ordered z.F ≤ 8)
    (a b : Edge) (ha : a ∈ z.F) (hb : b ∈ z.F)
    (ne : a ≠ b) (tr : 3 ≤ (a ∩ b).card)
    (x y : Site) (xy : x ≠ y) (hx : x ∉ a ∩ b) (hy : y ∉ a ∩ b)
    (lx : 2 ≤ lost z.F x) (ly : 2 ≤ lost z.F y) : 8 ≤ z.D z.F := by
  let M := star z.F x ∩ star z.F y
  have one := charge_bound z.F a b ha hb ne tr x x hx hx
  rw [inter_self] at one
  have joint := charge_bound z.F a b ha hb ne tr x y hx hy
  have inc : M ⊆ star z.F x := inter_subset_left
  have mono : ordered M ≤ ordered (star z.F x) := by
    calc
      _ ≤ ∑ p ∈ M, ∑ q ∈ star z.F x, extra p q :=
        sum_le_sum fun _ _ => sum_le_sum_of_subset inc
      _ ≤ _ := sum_le_sum_of_subset inc
  have mx := star_lost z.F x
  have my := star_lost z.F y
  change _ ≤ ordered z.F + ordered M at joint
  have exact4 : ordered M = 4 := by omega
  have both (p : Edge) (hp : p ∈ M) : p ∈ z.F ∧ x ∈ p ∧ y ∈ p := by
    obtain ⟨u,v⟩ := mem_inter.mp hp
    exact ⟨(mem_filter.mp u).1,(mem_filter.mp u).2,(mem_filter.mp v).2⟩
  have high (p : Edge) (hp : p ∈ M) (q : Edge) (hq : q ∈ M) : 2 ≤ (p ∩ q).card :=
    one_lt_card.mpr ⟨x,mem_inter.mpr ⟨(both p hp).2.1,(both q hq).2.1⟩,
      y,mem_inter.mpr ⟨(both p hp).2.2,(both q hq).2.2⟩,xy⟩
  have off (p : Edge) (hp : p ∈ M) (r : Edge) (sub : a ∩ b ⊆ r) : r ≠ p := by
    rintro rfl
    obtain ⟨rf,xr,yr⟩ := both r hp
    have cover : insert x (insert y (a ∩ b)) ⊆ r :=
      insert_subset xr (insert_subset yr sub)
    have count := card_le_card cover
    rw [card_insert_of_notMem (by simp [xy,hx]),card_insert_of_notMem hy,z.size_F rf] at count
    omega
  obtain ⟨c,hc,d,hd,cd,pair⟩ := extra_four M exact4 high
  have cf := (both c hc).1
  have df := (both d hd).1
  have all : ({a,b,c,d} : Family) ⊆ z.F := by
    simp [insert_subset_iff,ha,hb,cf,df]
  have charge : (∑ p ∈ ({a,b,c,d} : Family), (5-z.w p)) ≤ z.D z.F :=
    sum_le_sum_of_subset_of_nonneg all (fun p hp _ => z.deficit p hp)
  have na : a ∉ ({b,c,d} : Family) := by
    simp [ne,off c hc a inter_subset_left,off d hd a inter_subset_left]
  have nb : b ∉ ({c,d} : Family) := by
    simp [off c hc b inter_subset_right,off d hd b inter_subset_right]
  rw [sum_insert na,sum_insert nb,sum_pair cd] at charge
  linarith only [charge,pair_cost z ha hb ne tr,pair_cost z cf df cd pair]

theorem sites (z : Wide) (B : Edge) (lower : ∀ x ∈ B, 2 ≤ lost z.F x)
    (limit : ordered z.F ≤ 8) (pairs : 4 ≤ ordered z.F)
    (mom : 10 + ordered z.F ≤ 4 * B.card) : 8 ≤ z.D z.F := by
  by_cases hit : ∃ a ∈ z.F, ∃ b ∈ z.F, a ≠ b ∧ 3 ≤ (a ∩ b).card
  · obtain ⟨a,ha,b,hb,ne,tr⟩ := hit
    have three : (a ∩ b).card ≤ 3 := by
      by_contra! too_many
      have p : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left
        (by rw [z.size_F ha]; omega)
      have q : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right
        (by rw [z.size_F hb]; omega)
      exact ne (p.symm.trans q)
    have cover : B ⊆ (a ∩ b) ∪ (B \ (a ∩ b)) := by
      intro i hi
      by_cases h : i ∈ a ∩ b
      · exact mem_union.mpr (Or.inl h)
      exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hi,h⟩))
    have size := (card_le_card cover).trans (card_union_le _ _)
    have full : ordered z.F = 8 := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (B \ (a ∩ b)).card by omega)
      obtain ⟨xb,xn⟩ := mem_sdiff.mp hx
      have paid := charge_bound z.F a b ha hb ne tr x x xn xn
      rw [inter_self] at paid
      have l := lower x xb
      have r := star_lost z.F x
      omega
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (B \ (a ∩ b)).card by omega)
    obtain ⟨xb,xn⟩ := mem_sdiff.mp hx
    obtain ⟨yb,yn⟩ := mem_sdiff.mp hy
    exact outside_pair z limit a b ha hb ne tr x y xy xn yn (lower x xb) (lower y yb)
  push Not at hit
  have upper := bound_lost z.F 2 (fun a ha b hb ne => by have := hit a ha b hb ne; omega)
  have sub : ∑ x ∈ B, lost z.F x ≤ ∑ x, lost z.F x := sum_le_sum_of_subset (subset_univ B)
  have lo := sum_le_sum lower
  rw [sum_const,smul_eq_mul] at lo
  omega

end Loss

theorem loss47 (z : Wide) (t : z.F.card = 10) (maxf : ∀ x, deg z.F x ≤ 4)
    (many : ∀ x, deg z.F x = 4 → 2 ≤ lost z.F x) (pairs : 4 ≤ ordered z.F)
    (limit : ordered z.F ≤ 8) (small : z.D z.F ≤ 55/8) : False := by
  let B := univ.filter (fun x => deg z.F x = 4)
  have lower (x : Site) (hx : x ∈ B) : 2 ≤ lost z.F x := many x (mem_filter.mp hx).2
  have point (x : Site) (_ : x ∈ univ) :
      deg z.F x * deg z.F x ≤ 3*deg z.F x + (if deg z.F x = 4 then 4 else 0) := by
    have h := maxf x
    generalize deg z.F x = n at h ⊢
    interval_cases n <;> decide
  have moment := sum_le_sum point
  rw [ordered_eq _ z.all_fours z.four_hits,sum_add_distrib,← mul_sum,sum_deg _ z.all_fours,
    ← sum_filter,sum_const,smul_eq_mul,t] at moment
  have target : 10 + ordered z.F ≤ 4 * B.card := by unfold B; omega
  linarith only [small,Loss.sites z B lower limit pairs target]

end Stars15.Wide
