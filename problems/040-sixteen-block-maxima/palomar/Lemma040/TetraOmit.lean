module

public import Lemma040.TetraGeo

@[expose] public section

namespace Capacity16.Tetra
open Finset Weighted
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Tags omitted by at least one double-contact row, with its certified shape. -/
def omitted (A : Family) (D : Row) : Row :=
  tags.filter fun i => ∃ U ∈ A, 5 ≤ U.card ∧ cnt U D = 2 ∧
    U ⊆ stem D ∪ tags ∧ i ∉ U

theorem in_tags (A : Family) (D : Row) : omitted A D ⊆ tags := filter_subset _ _

theorem below {M N : Row} (S : Row) (h : M ⊆ N) : cnt S M ≤ cnt S N := by
  apply card_le_card
  intro i hi
  exact mem_inter.mpr ⟨(mem_inter.mp hi).1, h (mem_inter.mp hi).2⟩

theorem omit_strict {A : Family} {D S : Row} (s : S ∈ A)
    (size : 5 ≤ S.card) (t : cnt S tags = 2) (dbl : cnt S D = 2)
    (sh : S ⊆ stem D ∪ tags) : cnt S (omitted A D) < (omitted A D).card := by
  have miss : ¬tags ⊆ S := by
    intro sub
    have card : tags.card = 3 := by decide +kernel
    rw [cnt,inter_eq_right.mpr sub,card] at t
    omega
  obtain ⟨i, tag, out⟩ := not_subset.mp miss
  have marked : i ∈ omitted A D := mem_filter.mpr ⟨tag,S,s,size,dbl,sh,out⟩
  exact card_lt_card ⟨inter_subset_right, fun all => out (mem_inter.mp (all marked)).1⟩

/-- A one-tag row at a marked tag cannot meet the witnessing double via that tag. -/
theorem forced {k v : Nat} {A : Family} {w : Row → Nat} {D S : Row}
    (h : Weighted k v A w) (s : S ∈ A) (one : cnt S tags = 1)
    (geom : mid D ∈ S ∨ cnt S (stem D) = 0) :
    cnt S (omitted A D) ≤ inside (mid D) S := by
  have le : cnt S (omitted A D) ≤ 1 := (below S (in_tags A D)).trans one.le
  rcases geom with yes | no
  · rwa [inside,ite_eq_left yes]
  suffices cnt S (omitted A D) = 0 from this.le.trans (Nat.zero_le _)
  by_contra ne
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
  obtain ⟨is, io⟩ := mem_inter.mp hi
  obtain ⟨tag, U, u, _, _, sh, avoid⟩ := mem_filter.mp io
  obtain ⟨j, hj⟩ := h.meet S s U u
  obtain ⟨js, ju⟩ := mem_inter.mp hj
  rcases mem_union.mp (sh ju) with core | jt
  · have : 0 < cnt S (stem D) := card_pos.mpr ⟨j,mem_inter.mpr ⟨js,core⟩⟩
    omega
  · have ui : i ∈ S ∩ tags := mem_inter.mpr ⟨is,tag⟩
    have uj : j ∈ S ∩ tags := mem_inter.mpr ⟨js,jt⟩
    obtain ⟨a, same⟩ := card_eq_one.mp one
    rw [same,mem_singleton] at ui uj
    exact avoid ((uj.trans ui.symm) ▸ ju)

/-- A larger mask at equality pays for the second inequality, after moving
two nonnegative intersection terms to the left. -/
theorem large_charge {k v : Nat} {A : Family} {w : Row → Nat} {D S : Row}
    (h : Weighted k v A w) (s : S ∈ A) (n : S.card = 5) (f : Classified D S)
    {g : Nat} (sel : g = if (omitted A D).card = 0 then 4 else 2) :
    4*g + (omitted A D).card + g*cnt S D + cnt S (omitted A D) ≤
      g*S.card + inside (mid D) S + (omitted A D).card*cnt S tags := by
  rcases f with ⟨one,dc,geom⟩ | ⟨two,dc⟩ | ⟨two,dc,atM,sh⟩
  · have use := forced h s one geom
    rw [n, one, dc]
    omega
  · have use : cnt S (omitted A D) ≤ (omitted A D).card := card_le_card inter_subset_right
    rw [n, two, dc]
    omega
  · have miss := omit_strict s n.ge two dc sh
    have nz : (omitted A D).card ≠ 0 := by omega
    rw [ite_eq_right nz] at sel
    rw [n, two, dc, inside, ite_eq_left atM]
    omega

theorem small_table : ∀ D ∈ diags, ∀ S ∈ seven, cnt S tags = 0 ∧
    cnt S D = (if S = D then 4 else 1) ∧
    inside (mid D) S = (if S ∈ diags then if S = D then 0 else 1 else 0) := by
  decide +kernel

end Capacity16.Tetra
