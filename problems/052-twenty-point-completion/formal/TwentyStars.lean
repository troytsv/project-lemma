import TwentyBase

/-! The two endpoint counts in a link. Use only the original blocks. -/
namespace Twenty
open Finset

private theorem scale_sum (T : Row) (f : Fin 20 → ℕ) (n : ℕ) :
    (∑ y ∈ T, f y * n) = (∑ y ∈ T, f y) * n := by
  simpa only [Nat.nsmul_eq_mul] using sum_nsmul_assoc T f n

private theorem at_least_three (d : ℕ) (h : d ≤ 4)
    (eq : d * 6 = d * (d - 1) + 12) : 3 ≤ d := by
  have cases' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem row_extra {C : Family} (h : Packing C) {x : Fin 20} (hx : x ∈ fullPts C)
    (B : Row) (hb : B ∈ through C x) :
    (∑ D ∈ (through C x).erase B, extra x B D) = 11 := by
  have full : (through C x).card = 12 := full_mem.mp hx
  have same : ∀ D ∈ (through C x).erase B, extra x B D = 1 := by
    intro D hd
    have two := (link h x).2 full B hb D hd
    have e := extra_add (mem_through.mp hb).2 (mem_through.mp (mem_erase.mp hd).2).2
    omega
  rw [sum_congr rfl same, sum_const, Nat.nsmul_eq_mul, card_erase_of_mem hb, full]

theorem full_lower {C : Family} (h : Packing C) {x : Fin 20} (hx : x ∈ fullPts C) :
    ∀ y ∈ other x, 3 ≤ coDeg C x y := by
  have full : (through C x).card = 12 := full_mem.mp hx
  have exact_count : (∑ y ∈ other x, coDeg C x y * (coDeg C x y - 1)) = 132 := by
    unfold coDeg
    rw [ordered, sum_congr rfl (row_extra h hx), sum_const, Nat.nsmul_eq_mul, full]
  have le : ∀ y ∈ other x, coDeg C x y * 6 ≤ coDeg C x y * (coDeg C x y - 1) + 12 :=
    fun y hy => linear_bound _ (pair_bound h x y hy)
  have eq : (∑ y ∈ other x, coDeg C x y * 6) =
      ∑ y ∈ other x, (coDeg C x y * (coDeg C x y - 1) + 12) := by
    rw [scale_sum, sum_add_distrib, exact_count, sum_const, Nat.nsmul_eq_mul, card_other]
    unfold coDeg
    rw [link_mass h x, full]
  exact fun y hy => at_least_three _ (pair_bound h x y hy)
    ((sum_eq_sum_iff_of_le le).mp eq y hy)

private theorem unit_sum (T U : Row) (n : ℕ) :
    (∑ y ∈ T, if y ∈ U then n else 0) = (U ∩ T).card * n := by
  have cut : T.filter (fun y => y ∈ U) = U ∩ T := by
    ext y
    simp only [mem_filter, mem_inter, and_comm]
  rw [← sum_filter, cut, sum_const, Nat.nsmul_eq_mul]

private theorem sum_highs {C : Family} (h : Packing C) {x : Fin 20} (hx : x ∈ fullPts C)
    (T : Row) (ht : T ⊆ other x) :
    (∑ y ∈ T, coDeg C x y) = T.card * 3 + (highs C x ∩ T).card := by
  have cut : ∀ y ∈ T, coDeg C x y = 3 + if y ∈ highs C x then 1 else 0 := by
    intro y hy
    have ne := (mem_erase.mp (ht hy)).1
    have lo := full_lower h hx y (ht hy)
    have hi : coDeg C x y ≤ 4 := pair_bound h x y (ht hy)
    by_cases hit : y ∈ highs C x
    · rw [ite_eq_left hit, (high_mem.mp hit).2]
    · rw [ite_eq_right hit]
      have miss : coDeg C x y ≠ 4 := fun a => hit (high_mem.mpr ⟨ne, a⟩)
      omega
  rw [sum_congr rfl cut, sum_add_distrib, unit_sum, Nat.mul_one, sum_const, Nat.nsmul_eq_mul]

theorem star_full {C : Family} (h : Packing C) :
    ∀ x ∈ fullPts C, Star C x := by
  intro x hx
  have full : (through C x).card = 12 := full_mem.mp hx
  have sub : highs C x ⊆ other x := fun _ hy => (mem_filter.mp hy).1
  constructor
  · have t := sum_highs h hx (other x) (fun _ hy => hy)
    rw [card_other, inter_eq_left.mpr sub] at t
    unfold coDeg at t
    rw [link_mass h x, full] at t
    omega
  · intro z hz
    change z ∉ insert x (highs C x) at hz
    have ne : z ≠ x := fun e => hz (mem_insert.mpr (Or.inl e))
    have no : z ∉ highs C x := fun h' => hz (mem_insert.mpr (Or.inr h'))
    have mem : z ∈ other x := mem_erase.mpr ⟨ne, mem_univ z⟩
    have lo := full_lower h hx z mem
    have hi : coDeg C x z ≤ 4 := pair_bound h x z mem
    have miss : coDeg C x z ≠ 4 := fun a => no (high_mem.mpr ⟨ne, a⟩)
    omega
  · intro B hb
    obtain ⟨bc, bx⟩ := mem_through.mp hb
    have size : (other x ∩ B).card = 5 := by
      rw [other, erase_inter_left, univ_inter, card_erase_of_mem bx, h.1 B bc]
    have diag : extra x B B = 5 := by
      rw [extra, inter_eq_left.mpr (inter_subset_right : other x ∩ B ⊆ B), size]
    have count : (∑ y ∈ other x ∩ B, coDeg C x y) = 16 := by
      unfold coDeg
      rw [incidences]
      change (∑ D ∈ through C x, extra x B D) = 16
      rw [← sum_erase_add _ _ hb, row_extra h hx B hb, diag]
    rw [sum_highs h hx _ inter_subset_left, size, ← inter_assoc, inter_eq_left.mpr sub] at count
    omega

private theorem sparse_pair (d : ℕ) (hd : d ≤ 4) : d * 2 ≤ d * (d - 1) + 2 := by
  have cases' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl <;> decide

theorem low_highs {C : Family} (h : Near C) :
    ∀ x ∈ lows C, (highs C x ∩ fullPts C).card ≤ 2 := by
  intro x hx
  have eleven : (through C x).card = 11 := low_mem.mp hx
  have sub : fullPts C ⊆ other x := by
    intro y hy
    have ne : y ≠ x := by
      intro ey
      subst y
      have f : (through C x).card = 12 := full_mem.mp hy
      omega
    exact mem_erase.mpr ⟨ne, mem_univ y⟩
  have pointwise : ∀ y ∈ other x,
      coDeg C x y * 2 + (if y ∈ fullPts C then 2 else 0) +
          (if y ∈ highs C x ∩ fullPts C then 4 else 0) ≤
      coDeg C x y * (coDeg C x y - 1) + 2 := by
    intro y hy
    have hi : coDeg C x y ≤ 4 := pair_bound h.legal x y hy
    by_cases full : y ∈ fullPts C
    · rw [ite_eq_left full]
      have lo : 3 ≤ coDeg C x y := by
        rw [co_symm]
        exact full_lower h.legal full x (mem_erase.mpr ⟨(mem_erase.mp hy).1.symm, mem_univ _⟩)
      have cases' : coDeg C x y = 3 ∨ coDeg C x y = 4 := by omega
      rcases cases' with e | e
      · have a : y ∉ highs C x ∩ fullPts C := by
          intro z
          have four := (high_mem.mp (mem_inter.mp z).1).2
          omega
        rw [ite_eq_right a, e]
      · rw [ite_eq_left (mem_inter.mpr ⟨high_mem.mpr ⟨(mem_erase.mp hy).1, e⟩, full⟩), e]
    · have a : y ∉ highs C x ∩ fullPts C := fun z => full (mem_inter.mp z).2
      rw [ite_eq_right full, ite_eq_right a, Nat.add_zero, Nat.add_zero]
      exact sparse_pair _ hi
  have total := sum_le_sum pointwise
  have sub' : highs C x ∩ fullPts C ⊆ other x := fun _ hy => sub (mem_inter.mp hy).2
  rw [sum_add_distrib, sum_add_distrib, scale_sum, unit_sum, unit_sum,
    inter_eq_left.mpr sub, inter_eq_left.mpr sub', h.fourteen,
    sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_other] at total
  unfold coDeg at total
  rw [link_mass h.legal x, ordered, eleven] at total
  have le : ∀ B ∈ through C x, (∑ D ∈ (through C x).erase B, extra x B D) ≤ 10 := by
    intro B hb
    have bound : ∀ D ∈ (through C x).erase B, extra x B D ≤ 1 := by
      intro D hd
      obtain ⟨ne, hs⟩ := mem_erase.mp hd
      obtain ⟨bc, bx⟩ := mem_through.mp hb
      obtain ⟨dc, dx⟩ := mem_through.mp hs
      have sm := h.legal.2 B bc D dc ne.symm
      have eq := extra_add bx dx
      omega
    have a := sum_le_sum bound
    rw [sum_const, Nat.nsmul_eq_mul, card_erase_of_mem hb, eleven] at a
    exact a
  have a := sum_le_sum le
  rw [sum_const, Nat.nsmul_eq_mul, eleven] at a
  omega

end Twenty
