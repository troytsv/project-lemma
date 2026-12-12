import OriginalDegree47
import OriginalAffine47

open Finset
namespace Stars15.Envelope

/-- The original system with nine selected linear rows. No assumption of a
bound on the number of original patterns, or of equality in the load bounds. -/
structure Original (s F : Family) (w : Edge → ℝ) : Prop where
  hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
  pos : ∀ p ∈ s, 0 < w p
  cap : ∀ i, load s w i ≤ 93/4
  mass : 78 ≤ ∑ p ∈ s, w p
  sub : F ⊆ s
  rows : Rows F

namespace Original

def fours (s : Family) := s.filter fun p => p.card = 4
def short (s F : Family) := (triples s F).filter fun p => p.card = 4
def classOf (s F : Family) (p : Edge) :=
  (triples s F).filter fun q => active F ∩ q = active F ∩ p

variable {s F : Family} {w : Edge → ℝ} (h : Original s F w)
include h

theorem deg_le : ∀ x, deg F x ≤ 3 :=
  original_degree_cap s w h.hi h.pos h.cap h.mass F h.sub
    h.rows.nine h.rows.four h.rows.linear

theorem min_size {p : Edge} (hp : p ∈ s) : 4 ≤ p.card := by
  have lo (q : Edge) (hq : q ∈ s) : w q ≤ ((p ∩ q).card : ℝ) * w q :=
    le_mul_of_one_le_left (h.pos q hq).le
      (by exact_mod_cast (show 1 ≤ (p ∩ q).card from card_pos.mpr (h.hi p hp q hq)))
  have gap := (sum_le_sum lo).trans (total_cap h.cap p)
  by_contra! small
  have r : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  linarith [h.mass]

theorem four_mass : 165/4 ≤ ∑ p ∈ fours s, w p := by
  have lo (p : Edge) (hp : p ∈ s) :
      5 * w p ≤ ((univ ∩ p).card : ℝ) * w p + (if p.card = 4 then w p else 0) := by
    rw [univ_inter]
    split
    · next eq => rw [eq]; norm_num; linarith
    · next ne =>
        have size := h.min_size hp
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 5 ≤ p.card by omega)) (h.pos p hp).le
  have bound := sum_le_sum lo
  rw [←mul_sum, sum_add_distrib] at bound
  simp only [univ_inter] at bound
  have upper := total_cap h.cap univ
  rw [card_univ, Fintype.card_fin] at upper
  norm_num at upper
  rw [fours, sum_filter]
  linarith [h.mass]

theorem many : 33 ≤ ∑ q ∈ triples s F, w q := by
  have a := h.rows.triple_mass h.sub h.hi h.pos h.cap
  rw [h.rows.twelve h.deg_le] at a
  norm_num at a
  linarith [h.mass]

theorem cut {p : Edge} (hp : p ∈ s) :
    ∀ r ∈ F, ((active F ∩ p) ∩ r).Nonempty :=
  trim_hits (fun r hr => h.hi p hp r (h.sub hr))

theorem parts {p q : Edge} (hp : p ∈ triples s F) (hq : q ∈ triples s F) :
    active F ∩ p = active F ∩ q ∨ Disjoint (active F ∩ p) (active F ∩ q) := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  obtain ⟨qs,qc⟩ := mem_filter.mp hq
  exact h.rows.parallel h.deg_le pc (h.cut ps) qc (h.cut qs)

theorem full {p : Edge} (hp : p ∈ fours s) (ne : p ∉ short s F) : p ⊆ active F := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  have a := h.rows.three_min (fun r hr => h.hi p ps r (h.sub hr))
  have b : (active F ∩ p).card ≠ 3 :=
    fun eq => ne (mem_filter.mpr ⟨mem_filter.mpr ⟨ps,eq⟩,pc⟩)
  have eq : p = active F ∩ p :=
    (eq_of_subset_of_card_le inter_subset_right (by omega)).symm
  exact eq ▸ inter_subset_left

/-- A class occupies three loads. Every fully active four must pay into
these loads as well, and none of the latter is in the class. -/
theorem charge {p : Edge} (hp : p ∈ triples s F) :
    3 * (∑ q ∈ classOf s F p, w q) + (∑ q ∈ fours s, w q) ≤
      3 * (93/4) + ∑ q ∈ short s F, w q := by
  let A := fours s \ short s F
  let G := classOf s F p
  let B := active F ∩ p
  have size : B.card = 3 := (mem_filter.mp hp).2
  have inc : short s F ⊆ fours s := by
    intro q hq
    obtain ⟨qt,qc⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp qt).1,qc⟩
  have dis : Disjoint G A := by
    apply disjoint_left.mpr
    intro q hq ha
    obtain ⟨q4,qn⟩ := mem_sdiff.mp ha
    exact qn (mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp q4).2⟩)
  have sub : G ∪ A ⊆ s := by
    intro q hq
    rcases mem_union.mp hq with hg | ha
    · exact (mem_filter.mp (mem_filter.mp hg).1).1
    · exact (mem_filter.mp (mem_sdiff.mp ha).1).1
  let u (q : Edge) := ((B ∩ q).card : ℝ) * w q
  have cls (q : Edge) (hq : q ∈ G) : u q = 3 * w q := by
    have subq : B ⊆ q := by
      unfold B
      rw [← (mem_filter.mp hq).2]
      exact inter_subset_right
    unfold u
    rw [inter_eq_left.mpr subq,size]
    norm_num
  have one (q : Edge) (hq : q ∈ A) : w q ≤ u q := by
    obtain ⟨q4,qn⟩ := mem_sdiff.mp hq
    have qs := (mem_filter.mp q4).1
    obtain ⟨x,hx⟩ := h.hi p (mem_filter.mp hp).1 q qs
    obtain ⟨xp,xq⟩ := mem_inter.mp hx
    have meet : (B ∩ q).Nonempty :=
      ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨h.full q4 qn xq,xp⟩,xq⟩⟩
    exact le_mul_of_one_le_left (h.pos q qs).le
      (by exact_mod_cast (show 1 ≤ (B ∩ q).card from card_pos.mpr meet))
  have bound : (∑ q ∈ G ∪ A, u q) ≤ B.card * (93/4 : ℝ) := by
    apply le_trans _ (total_cap h.cap B)
    exact sum_le_sum_of_subset_of_nonneg sub
      (fun q qs _ => mul_nonneg (Nat.cast_nonneg _) (h.pos q qs).le)
  rw [sum_union dis, sum_congr rfl cls, ←mul_sum, size] at bound
  norm_num at bound
  have add : (∑ q ∈ A, w q) + (∑ q ∈ short s F, w q) = ∑ q ∈ fours s, w q :=
    sum_sdiff inc
  change 3 * (∑ q ∈ G, w q) + _ ≤ _
  linarith [sum_le_sum one]

end Original
end Stars15.Envelope
