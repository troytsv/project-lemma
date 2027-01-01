import TwentyStars
import TwentyCore
import TwentyResidual

namespace Twenty

open Finset

private theorem grp_symm (C : Family) (x y : Fin 20) :
    y ∈ groupAt C x ↔ x ∈ groupAt C y := by
  rw [groupAt, groupAt, mem_insert, mem_insert, high_symm, eq_comm]

private theorem no_both {C : Family} {x : Fin 20} (h : x ∈ lows C) : x ∉ fullPts C := by
  rw [full_mem]
  have := low_mem.mp h
  omega

private theorem split_count {C : Family} (h : Near C) (S : Row) :
    (S ∩ fullPts C).card + (S ∩ lows C).card = S.card := by
  have eq : S \ fullPts C = S ∩ lows C := by
    ext z
    rw [mem_sdiff, mem_inter, full_mem, low_mem]
    have hz := h.spread z
    exact and_congr_right fun _ => by omega
  rw [← eq, card_inter_add_card_sdiff]

private theorem low_partners {C : Family} (h : Near C) :
    ∀ y ∈ lows C, (groupAt C y ∩ fullPts C).card ≤ 2 := by
  intro y hy
  have sub : groupAt C y ∩ fullPts C ⊆ highs C y ∩ fullPts C := by
    intro z hz
    obtain ⟨a, b⟩ := mem_inter.mp hz
    rw [groupAt] at a
    rcases mem_insert.mp a with eq | good
    · subst z
      exact False.elim (no_both hy b)
    · exact mem_inter.mpr ⟨good, b⟩
  exact le_trans (card_le_card sub) (low_highs h y hy)

private theorem swap_count (C : Family) (S T : Row) :
    (∑ x ∈ S, (groupAt C x ∩ T).card) = ∑ y ∈ T, (groupAt C y ∩ S).card := by
  have step (x : Fin 20) (R : Row) :
      (groupAt C x ∩ R).card = ∑ z ∈ R, if z ∈ groupAt C x then 1 else (0 : ℕ) := by
    have cut : R.filter (fun z => z ∈ groupAt C x) = groupAt C x ∩ R := by
      ext z
      simp only [mem_filter, mem_inter, and_comm]
    rw [← sum_filter, cut, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
  have loop (A B : Row) : (∑ x ∈ A, (groupAt C x ∩ B).card) =
      ∑ x ∈ A, ∑ y ∈ B, if y ∈ groupAt C x then 1 else (0 : ℕ) :=
    sum_congr rfl fun x _ => step x B
  rw [loop S T, loop T S, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hy : y ∈ groupAt C x
  · rw [ite_eq_left hy, ite_eq_left ((grp_symm C x y).mp hy)]
  · rw [ite_eq_right hy, ite_eq_right (mt (grp_symm C x y).mpr hy)]

private theorem count_twice {C : Family} (h : Near C) {B : Row} (hb : B ∈ C)
    (many : 2 < (lows C ∩ B).card) (x : Fin 20) (hx : x ∈ fullPts C) :
    2 ≤ (groupAt C x ∩ lows C).card + (groupAt C x ∩ (B ∩ fullPts C)).card := by
  have stars := star_full h.legal
  have size := group_size (stars x hx)
  have same : ∀ z ∈ groupAt C x, z ∈ fullPts C → groupAt C z = groupAt C x := by
    intro z hz fz
    rw [groupAt] at hz
    rcases mem_insert.mp hz with eq | hy
    · rw [eq]
    · exact common_group h.legal (stars x hx) (stars z fz) hy
  by_cases allfull : groupAt C x ⊆ fullPts C
  · have q : Quartet C (groupAt C x) :=
      ⟨size, allfull, fun z hz => same z hz (allfull hz)⟩
    have nz : ¬Disjoint (groupAt C x) B := by
      intro no
      have := avoid_quartet h stars q hb no
      omega
    obtain ⟨z, zs, zb⟩ := Finset.not_disjoint_iff.mp nz
    have fz := allfull zs
    have one := (stars z fz).one B (mem_through.mpr ⟨hb, zb⟩)
    have sub : insert z (highs C z ∩ B) ⊆ groupAt C x ∩ (B ∩ fullPts C) := by
      intro w hw
      have both : w ∈ groupAt C x ∧ w ∈ B := by
        rcases mem_insert.mp hw with eq | ha
        · subst w
          exact ⟨zs, zb⟩
        · have hz' : w ∈ groupAt C z := mem_insert.mpr (Or.inr (mem_inter.mp ha).1)
          rw [q.same z zs] at hz'
          exact ⟨hz', (mem_inter.mp ha).2⟩
      exact mem_inter.mpr ⟨both.1, mem_inter.mpr ⟨both.2, allfull both.1⟩⟩
    have no : z ∉ highs C z ∩ B := fun a => (high_mem.mp (mem_inter.mp a).1).1 rfl
    have two := card_le_card sub
    rw [card_insert_of_notMem no, one] at two
    omega
  · obtain ⟨y, ys, yn⟩ := Finset.not_subset.mp allfull
    have low : y ∈ lows C := low_mem.mpr ((h.spread y).resolve_right (mt full_mem.mpr yn))
    have sub : groupAt C x ∩ fullPts C ⊆ groupAt C y ∩ fullPts C := by
      intro z hz
      obtain ⟨zs, zf⟩ := mem_inter.mp hz
      refine mem_inter.mpr ⟨(grp_symm C z y).mp ?_, zf⟩
      rw [same z zs zf]
      exact ys
    have cap := le_trans (card_le_card sub) (low_partners h y low)
    have total := split_count h (groupAt C x)
    omega

/-- The six labels of degree eleven agree with every original row. -/
theorem missing_fits {C : Family} (h : Near C) :
    ∀ B ∈ C, (lows C ∩ B).card ≤ 2 := by
  intro B hb
  by_contra bad
  have t := sum_le_sum (count_twice h hb (Nat.lt_of_not_le bad))
  rw [sum_const, Nat.nsmul_eq_mul, h.fourteen, sum_add_distrib,
    swap_count C (fullPts C) (lows C), swap_count C (fullPts C) (B ∩ fullPts C)] at t
  have lo := sum_le_sum (low_partners h)
  rw [sum_const, Nat.nsmul_eq_mul, h.six] at lo
  have hi' : ∀ y ∈ B ∩ fullPts C, (groupAt C y ∩ fullPts C).card ≤ 4 := by
    intro y hy
    have f := (mem_inter.mp hy).2
    rw [← group_size (star_full h.legal y f)]
    exact card_le_card inter_subset_left
  have hi := sum_le_sum hi'
  rw [sum_const, Nat.nsmul_eq_mul] at hi
  have size := split_count h B
  rw [h.legal.1 B hb, inter_comm B (lows C)] at size
  omega

end Twenty
