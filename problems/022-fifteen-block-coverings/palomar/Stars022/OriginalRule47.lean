module

public import Stars022.OriginalTriple47

@[expose] public section

-- OriginalMass47.lean
section
open Finset
namespace Stars15.Envelope

/-- Restrict to the active sites of the chosen rows, while keeping the
weights and the full pattern set s unchanged. -/
def triples (s F : Family) := s.filter (fun p => (active F ∩ p).card = 3)

theorem trim_hits {F : Family} {P : Edge} (hit : ∀ p ∈ F, (P ∩ p).Nonempty) :
    ∀ p ∈ F, ((active F ∩ P) ∩ p).Nonempty := by
  intro p hp
  obtain ⟨x,hx⟩ := hit p hp
  obtain ⟨xp,xr⟩ := mem_inter.mp hx
  have xa : x ∈ active F :=
    mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,xr⟩⟩⟩
  exact ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xp⟩,xr⟩⟩

theorem Rows.three_min {F : Family} (h : Rows F) {P : Edge}
    (hit : ∀ p ∈ F, (P ∩ p).Nonempty) : 3 ≤ (active F ∩ P).card := by
  have low : ∀ p ∈ F, 1 ≤ ((active F ∩ P) ∩ p).card :=
    fun p hp => card_pos.mpr (trim_hits hit p hp)
  have count := sum_le_sum low
  rw [sum_const, smul_eq_mul, h.nine, Inverse.incidences_one] at count
  have cap := sum_le_sum (s := active F ∩ P) (fun i _ => h.degree_cap i)
  rw [sum_const, smul_eq_mul] at cap
  omega

theorem total_cap {s : Family} {w : Edge → ℝ} {C : ℝ}
    (cap : ∀ i, load s w i ≤ C) (P : Edge) :
    (∑ q ∈ s, ((P ∩ q).card : ℝ) * w q) ≤ P.card * C := by
  have lim := sum_le_sum (s := P) (fun x _ => cap x)
  rw [sum_const,nsmul_eq_mul] at lim
  rw [Inverse.load_sum]
  exact lim

theorem Rows.triple_mass {s F : Family} (h : Rows F) {w : Edge → ℝ} {C : ℝ}
    (sub : F ⊆ s) (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (pos : ∀ q ∈ s, 0 < w q) (cap : ∀ i, load s w i ≤ C) :
    4 * (∑ q ∈ s, w q) ≤ (active F).card * C + ∑ q ∈ triples s F, w q := by
  have lower (q : Edge) (hq : q ∈ s) :
      4 * w q ≤ ((active F ∩ q).card : ℝ) * w q +
        (if (active F ∩ q).card = 3 then w q else 0) := by
    have a := h.three_min (fun p hp => hi q hq p (sub hp))
    split
    · next eq => rw [eq]; norm_num; linarith
    · next ne =>
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 4 ≤ (active F ∩ q).card by omega)) (pos q hq).le
  have z := sum_le_sum lower
  rw [← mul_sum,sum_add_distrib] at z
  rw [triples,sum_filter]
  exact z.trans (add_le_add_left (total_cap cap (active F)) _)

/-- Count the extra contacts with a fixed member P in addition to the
single contact guaranteed by intersection throughout s. -/
theorem extra_cap {s t : Family} {w : Edge → ℝ} {C : ℝ}
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) (pos : ∀ q ∈ s, 0 < w q)
    (cap : ∀ i, load s w i ≤ C) {P : Edge} (hp : P ∈ s)
    (sub : t ⊆ s) (k : ℕ) (high : ∀ q ∈ t, k + 1 ≤ (P ∩ q).card) :
    (∑ q ∈ s, w q) + k * (∑ q ∈ t, w q) ≤ P.card * C := by
  have lower : (∑ q ∈ t, (k : ℝ) * w q) ≤
      ∑ q ∈ s, (((P ∩ q).card : ℝ) - 1) * w q := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · apply sum_le_sum
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (pos _ (sub hq)).le
      rw [le_sub_iff_add_le]
      exact_mod_cast high q hq
    · intro q hq _
      apply mul_nonneg _ (pos q hq).le
      apply sub_nonneg.mpr
      exact_mod_cast (show 1 ≤ (P ∩ q).card from card_pos.mpr (hi P hp q hq))
  simp only [← mul_sum,sub_mul,one_mul,sum_sub_distrib] at lower
  linarith [total_cap cap P]

end Stars15.Envelope
end

-- OriginalDegree47.lean
section
open Finset
namespace Stars15.Envelope

/-- All members of triples s F contain the same three active sites. -/
theorem Rows.shared {s F : Family} (h : Rows F) (sub : F ⊆ s)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) {x : Site} (dx : deg F x = 4)
    {p q : Edge} (hp : p ∈ triples s F) (hq : q ∈ triples s F) :
    active F ∩ p = active F ∩ q := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  obtain ⟨qs,qc⟩ := mem_filter.mp hq
  exact h.unique_triple dx pc (trim_hits (fun r hr => hi p ps r (sub hr)))
    qc (trim_hits (fun r hr => hi q qs r (sub hr)))

/-- At this density a degree-four label would force all patterns having
three active sites to be one and the same overweight five-set. -/
theorem Rows.no_four {s F : Family} (h : Rows F) {w : Edge → ℝ} {C : ℝ}
    (sub : F ⊆ s) (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (pos : ∀ q ∈ s, 0 < w q) (cap : ∀ i, load s w i ≤ C)
    (cp : 0 < C) (high : 57 * C < 17 * ∑ q ∈ s, w q)
    {x : Site} (dx : deg F x = 4) : False := by
  have dim := h.thirteen dx
  have many := h.triple_mass sub hi pos cap
  rw [dim] at many
  norm_num at many
  have subset : triples s F ⊆ s := filter_subset _ _
  have size (p : Edge) (hp : p ∈ triples s F) : 5 ≤ p.card := by
    have contact (q : Edge) (hq : q ∈ triples s F) : 2 + 1 ≤ (p ∩ q).card := by
      have subsetPQ : active F ∩ p ⊆ p ∩ q := by
        intro i hip
        exact mem_inter.mpr ⟨(mem_inter.mp hip).2,
          (mem_inter.mp (show i ∈ active F ∩ q by rw [←h.shared sub hi dx hp hq]; exact hip)).2⟩
      have lower := card_le_card subsetPQ
      rw [(mem_filter.mp hp).2] at lower
      exact lower
    have upper := extra_cap hi pos cap (subset hp) subset 2 contact
    norm_num at upper
    by_contra! small
    have lim := mul_le_mul_of_nonneg_right
      (show (p.card : ℝ) ≤ 4 by exact_mod_cast (show p.card ≤ 4 by omega)) cp.le
    linarith
  have exist : (triples s F).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at many
    linarith
  obtain ⟨p,hp⟩ := exist
  let carrier := (active F ∩ p) ∪ (univ \ active F)
  have small : carrier.card ≤ 5 := by
    have lim := card_union_le (active F ∩ p) (univ \ active F)
    rw [(mem_filter.mp hp).2,card_sdiff_of_subset (subset_univ _),dim,card_univ,
        Fintype.card_fin] at lim
    exact lim
  have same (q : Edge) (hq : q ∈ triples s F) : q = carrier := by
    refine eq_of_subset_of_card_le ?_ (small.trans (size q hq))
    intro i hq'
    by_cases a : i ∈ active F
    · apply mem_union_left
      rw [h.shared sub hi dx hp hq]
      exact mem_inter.mpr ⟨a,hq'⟩
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,a⟩)
  have pc : p.card = 5 := le_antisymm (by rw [same p hp]; exact small) (size p hp)
  have final := extra_cap hi pos cap (subset hp) subset 4 (by
    intro q hq
    rw [(same q hq).trans (same p hp).symm, inter_self,pc])
  rw [pc] at final
  norm_num at final
  linarith

/-- Physical form of the degree bound. Only the chosen rows have specified
cardinalities. No cardinality bound or tightness is assumed on s. -/
theorem original_degree_cap (s : Family) (w : Edge → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) (pos : ∀ p ∈ s, 0 < w p)
    (cap : ∀ x : Site, load s w x ≤ 93/4) (mass : 78 ≤ ∑ p ∈ s, w p)
    (F : Family) (sub : F ⊆ s) (nine : F.card = 9)
    (four : ∀ p ∈ F, p.card = 4)
    (linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1)
    (x : Site) : deg F x ≤ 3 := by
  have h : Rows F := ⟨nine,four,linear⟩
  have bound := h.degree_cap x
  by_contra! large
  exact h.no_four sub hi pos cap (by norm_num) (by linarith)
    (show deg F x = 4 by omega)

end Stars15.Envelope
end

-- OriginalAffine47.lean
section
open Finset
namespace Stars15.Envelope.Rows

variable {F : Family} (h : Rows F) (cap : ∀ x : Site, deg F x ≤ 3)
include h cap

/-- Four degrees on one row add up to twelve, so each attains the cap. -/
theorem three {x : Site} (hx : x ∈ active F) : deg F x = 3 := by
  obtain ⟨p,hp⟩ := card_pos.mp (mem_filter.mp hx).2
  obtain ⟨pf,xp⟩ := mem_filter.mp hp
  have le (y : Site) (_ : y ∈ p) : deg F y ≤ 3 := cap y
  exact (sum_eq_sum_iff_of_le le).mp (by
    rw [h.row_sum p pf,sum_const,smul_eq_mul,h.four p pf]) x xp

theorem twelve : (active F).card = 12 := by
  have eq := Inverse.incidences_one F (active F)
  have size (p : Edge) (hp : p ∈ F) : (active F ∩ p).card = 4 := by
    have sub : p ⊆ active F := fun x hx =>
      mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩⟩⟩
    rw [inter_eq_right.mpr sub,h.four p hp]
  rw [sum_congr rfl size,sum_const,smul_eq_mul,h.nine,
      sum_congr rfl (fun _ hx => h.three cap hx),sum_const,smul_eq_mul] at eq
  omega

/-- Every hitting triple consists entirely of active sites of degree three
and meets each of the nine rows exactly once. -/
theorem triple_exact {B : Edge} (b : B.card = 3)
    (hit : ∀ p ∈ F, (B ∩ p).Nonempty) :
    (∀ x ∈ B, deg F x = 3) ∧ ∀ p ∈ F, (B ∩ p).card = 1 := by
  have lo (p : Edge) (hp : p ∈ F) : 1 ≤ (B ∩ p).card := card_pos.mpr (hit p hp)
  have hi (x : Site) (_ : x ∈ B) : deg F x ≤ 3 := cap x
  have l := sum_le_sum lo
  have u := sum_le_sum hi
  rw [sum_const,smul_eq_mul,h.nine,Inverse.incidences_one] at l
  rw [sum_const,smul_eq_mul,b] at u
  constructor
  · exact (sum_eq_sum_iff_of_le hi).mp (by rw [sum_const,smul_eq_mul,b]; omega)
  · intro p hp
    symm
    exact (sum_eq_sum_iff_of_le lo).mp (by
      rw [sum_const,smul_eq_mul,h.nine,Inverse.incidences_one]; omega) p hp

/-- A site in the difference meets each site of the second triple on
some row. A common site would give two hits there by the first triple. -/
theorem parallel {B C : Edge}
    (b : B.card = 3) (hb : ∀ p ∈ F, (B ∩ p).Nonempty)
    (c : C.card = 3) (hc : ∀ p ∈ F, (C ∩ p).Nonempty) :
    B = C ∨ Disjoint B C := by
  by_cases eq : B = C
  · exact Or.inl eq
  have bad : ¬ B ⊆ C := fun sub => eq (eq_of_subset_of_card_le sub (by omega))
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr bad
  obtain ⟨xb,xc⟩ := mem_sdiff.mp hx
  obtain ⟨db,one⟩ := h.triple_exact cap b hb
  right
  apply disjoint_left.mpr
  intro y yb yc
  have xy := (h.outside hc xc).2 ((db x xb).trans c.symm) y yc
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < freq F x y by rw [xy]; decide)
  obtain ⟨px,yp⟩ := mem_filter.mp hp
  obtain ⟨pf,xp⟩ := mem_filter.mp px
  have same := card_le_one.mp (one p pf).le x (mem_inter.mpr ⟨xb,xp⟩)
    y (mem_inter.mpr ⟨yb,yp⟩)
  exact xc (same.symm ▸ yc)

/-- The four sites account for twelve ordered pairs off the diagonal.
If the four were missing, the sum of the squared intersections would
require at least thirteen incidences, but only twelve are available. -/
theorem recover {P : Edge} (size : P.card = 4)
    (hit : ∀ p ∈ F, (P ∩ p).Nonempty)
    (pair : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → 1 ≤ freq F x y) : P ∈ F := by
  have lower (x : Site) (hx : x ∈ P) :
      deg F x + 3 ≤ ∑ p ∈ star F x, (P ∩ p).card := by
    rw [star_incidence,← add_sum_erase P _ hx,freq_self_row]
    have u := sum_le_sum (s := P.erase x)
      (fun y hy => pair x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,size] at u
    omega
  have sq := sum_le_sum lower
  rw [sum_add_distrib,sum_const,smul_eq_mul,size,← Inverse.incidences] at sq
  have bound := sum_le_sum (s := P) (fun x _ => cap x)
  rw [sum_const,smul_eq_mul,size] at bound
  by_contra absent
  have upper (p : Edge) (hp : p ∈ F) :
      (P ∩ p).card * (P ∩ p).card + 3 ≤ 4 * (P ∩ p).card := by
    have a := card_pos.mpr (hit p hp)
    have b : (P ∩ p).card < 4 := by
      by_contra! hh
      have l : P ∩ p = P := eq_of_subset_of_card_le inter_subset_left (by omega)
      have r : P ∩ p = p := eq_of_subset_of_card_le inter_subset_right
        (by rw [h.four p hp]; exact hh)
      exact absent ((l.symm.trans r).symm ▸ hp)
    generalize (P ∩ p).card = m at *
    interval_cases m <;> decide
  have high := sum_le_sum upper
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.nine,← mul_sum,Inverse.incidences_one] at high
  omega

end Stars15.Envelope.Rows
end

-- OriginalCharge47.lean
section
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
end

-- OriginalDummy47.lean
section
open Finset
namespace Stars15.Envelope.Original

variable {s F : Family} {w : Edge → ℝ}

theorem short_site {p : Edge} (hp : p ∈ short s F) :
    ∃ d ∈ p, d ∉ active F := by
  obtain ⟨ht,pc⟩ := mem_filter.mp hp
  have b := (mem_filter.mp ht).2
  by_contra! sub
  have a : p ⊆ active F := fun d hd => sub d hd
  rw [inter_eq_right.mpr a,pc] at b
  contradiction

theorem short_form {p : Edge} {d : Site} (hp : p ∈ short s F)
    (dp : d ∈ p) (out : d ∉ active F) : p = insert d (active F ∩ p) := by
  obtain ⟨ht,pc⟩ := mem_filter.mp hp
  have b := (mem_filter.mp ht).2
  symm
  exact eq_of_subset_of_card_le (insert_subset dp inter_subset_right)
    (by rw [card_insert_of_notMem (fun h => out (mem_inter.mp h).1),b,pc])

variable (h : Original s F w)
include h

/-- Each inactive label is missed by some pattern with three active sites.
The inequality in fact holds for an arbitrary label. -/
theorem miss (d : Site) : ∃ q ∈ triples s F, d ∉ q := by
  by_contra! all
  have sub : triples s F ⊆ star s d := by
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1, all q hq⟩
  have le : (∑ q ∈ triples s F, w q) ≤ load s w d :=
    sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => (h.pos q (mem_filter.mp hq).1).le)
  linarith [h.many,h.cap d]

theorem equal_or_site {p q : Edge} {d : Site} (hp : p ∈ short s F)
    (dp : d ∈ p) (out : d ∉ active F) (hq : q ∈ triples s F) :
    active F ∩ p = active F ∩ q ∨ d ∈ q := by
  have pt := (mem_filter.mp hp).1
  rcases h.parts pt hq with eq | dis
  · exact Or.inl eq
  right
  obtain ⟨x,hx⟩ := h.hi p (mem_filter.mp pt).1 q (mem_filter.mp hq).1
  obtain ⟨xp,xq⟩ := mem_inter.mp hx
  have xp' : x ∈ insert d (active F ∩ p) := by rw [← short_form hp dp out]; exact xp
  rcases mem_insert.mp xp' with eq | mem
  · exact eq ▸ xq
  · exact (disjoint_left.mp dis mem (mem_inter.mpr ⟨(mem_inter.mp mem).1,xq⟩)).elim

/-- If two fours have different active triples then both must use the same
remaining label d. A pattern missing d would have to realize both triples. -/
theorem same_short {p q : Edge} (hp : p ∈ short s F) (hq : q ∈ short s F) :
    active F ∩ p = active F ∩ q := by
  obtain ⟨d,dp,out⟩ := short_site hp
  obtain ⟨r,hr,dr⟩ := h.miss d
  rcases h.equal_or_site hp dp out (mem_filter.mp hq).1 with eq | dq
  · exact eq
  have pr := (h.equal_or_site hp dp out hr).resolve_right dr
  have qr := (h.equal_or_site hq dq out hr).resolve_right dr
  exact pr.trans qr.symm

theorem at_most_three {p : Edge} (hp : p ∈ short s F) : (short s F).card ≤ 3 := by
  let U := univ \ active F
  have lim : U.card = 3 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.rows.twelve h.deg_le]
  have sub : short s F ⊆ U.image (fun d => insert d (active F ∩ p)) := by
    intro q hq
    obtain ⟨d,dq,out⟩ := short_site hq
    refine mem_image.mpr ⟨d,mem_sdiff.mpr ⟨mem_univ _,out⟩,?_⟩
    exact (congrArg (insert d) (h.same_short hp hq)).trans (short_form hq dq out).symm
  exact (card_le_card sub).trans (card_image_le.trans lim.le)

/-- Charge all patterns outside the class to d, and charge p a second time.
These are distinct physical patterns since p belongs to the class. -/
theorem outside_mass {p : Edge} (hp : p ∈ short s F) :
    (∑ q ∈ triples s F, w q) + w p ≤ (∑ q ∈ classOf s F p, w q) + 93/4 := by
  obtain ⟨d,dp,out⟩ := short_site hp
  let G := classOf s F p
  have pg : p ∈ G := mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩
  have diff : p ∉ triples s F \ G := fun hd => (mem_sdiff.mp hd).2 pg
  have sub : insert p (triples s F \ G) ⊆ star s d := by
    intro q hq
    rcases mem_insert.mp hq with eq | mem
    · subst q
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,dp⟩
    obtain ⟨qt,qg⟩ := mem_sdiff.mp mem
    refine mem_filter.mpr ⟨(mem_filter.mp qt).1,?_⟩
    exact (h.equal_or_site hp dp out qt).resolve_left
      (fun eq => qg (mem_filter.mpr ⟨qt,eq.symm⟩))
  have bound : (∑ q ∈ insert p (triples s F \ G), w q) ≤ load s w d :=
    sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => (h.pos q (mem_filter.mp hq).1).le)
  rw [sum_insert diff] at bound
  have eq : (∑ q ∈ triples s F \ G, w q) + (∑ q ∈ G, w q) =
      (∑ q ∈ triples s F, w q) := sum_sdiff (filter_subset _ _)
  change _ ≤ (∑ q ∈ G, w q) + _
  linarith [h.cap d]

theorem no_short : short s F = ∅ := by
  by_contra ne
  obtain ⟨p,hp,maximal⟩ := exists_max_image (short s F) w (nonempty_iff_ne_empty.mpr ne)
  have upper := sum_le_sum maximal
  rw [sum_const,nsmul_eq_mul] at upper
  have size : ((short s F).card : ℝ) ≤ 3 := by exact_mod_cast h.at_most_three hp
  have pos := h.pos p (mem_filter.mp (mem_filter.mp hp).1).1
  have lim := mul_le_mul_of_nonneg_right size pos.le
  linarith [h.outside_mass hp,h.charge (mem_filter.mp hp).1,h.many,h.four_mass]

end Stars15.Envelope.Original
end

-- OriginalRule47.lean
section
open Finset
namespace Stars15.Envelope
namespace Original

variable {s F : Family} {w : Edge → ℝ} (h : Original s F w)
include h

theorem all_active {p : Edge} (hp : p ∈ fours s) : p ⊆ active F :=
  h.full hp (by rw [h.no_short]; simp)

/-- At most 19/2 weight of three-active patterns can go through a given
active site. If there are any, they all have the same active triple. -/
theorem light {x : Site} (hx : x ∈ active F) :
    load (triples s F) w x ≤ 19/2 := by
  by_cases none : star (triples s F) x = ∅
  · rw [load,none,sum_empty]; norm_num
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr none
  obtain ⟨pt,xp⟩ := mem_filter.mp hp
  have sub : star (triples s F) x ⊆ classOf s F p := by
    intro q hq
    obtain ⟨qt,xq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨qt,(h.parts qt pt).resolve_right ?_⟩
    intro dis
    exact disjoint_left.mp dis (mem_inter.mpr ⟨hx,xq⟩) (mem_inter.mpr ⟨hx,xp⟩)
  have le : load (triples s F) w x ≤ ∑ q ∈ classOf s F p, w q :=
    sum_le_sum_of_subset_of_nonneg sub (fun q hq _ =>
      (h.pos q (mem_filter.mp (mem_filter.mp hq).1).1).le)
  have upper := h.charge pt
  rw [h.no_short, sum_empty] at upper
  linarith [h.four_mass]

/-- A missing pair lets us erase one of the two sites and still meet the
whole triple family. The three remaining loads cannot then cover its mass. -/
theorem recover_four {p : Edge} (hp : p ∈ fours s) : p ∈ F := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  have old := h.all_active hp
  apply h.rows.recover h.deg_le pc (fun r hr => h.hi p ps r (h.sub hr))
  intro x xp y yp yx
  by_contra! missing
  have cover (q : Edge) (hq : q ∈ triples s F) : (p.erase x ∩ q).Nonempty := by
    obtain ⟨qs,qc⟩ := mem_filter.mp hq
    by_cases xq : x ∈ q
    · have yq : y ∈ q := by
        by_contra no
        have out : y ∉ active F ∩ q := fun hy => no (mem_inter.mp hy).2
        have pair := (h.rows.outside (h.cut qs) out).2
          ((h.rows.three h.deg_le (old yp)).trans qc.symm) x (mem_inter.mpr ⟨old xp,xq⟩)
        have same : star (star F y) x = star (star F x) y := by
          ext r
          simp only [star,mem_filter]
          tauto
        unfold freq deg at pair
        rw [same] at pair
        exact missing.ne pair
      exact ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨yx,yp⟩,yq⟩⟩
    obtain ⟨z,hz⟩ := h.hi p ps q qs
    obtain ⟨zp,zq⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => xq (e ▸ zq),zp⟩,zq⟩⟩
  have lo (q : Edge) (hq : q ∈ triples s F) :
      w q ≤ ((p.erase x ∩ q).card : ℝ) * w q :=
    le_mul_of_one_le_left (h.pos q (mem_filter.mp hq).1).le
      (by exact_mod_cast (show 1 ≤ (p.erase x ∩ q).card from card_pos.mpr (cover q hq)))
  have lower := sum_le_sum lo
  rw [Inverse.load_sum] at lower
  have upper := sum_le_sum (s := p.erase x)
    (fun i hi => h.light (old (mem_erase.mp hi).2))
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem xp,pc] at upper
  norm_num at upper
  linarith [h.many]

end Original

/-- All four-sets in the original family belong to the chosen nine. -/
theorem original_rule : OriginalRule := by
  intro s w hi pos cap mass linear
  obtain ⟨F,sub,nine,four,meet⟩ := linear
  have h : Original s F w := ⟨hi,pos,cap,mass,sub,⟨nine,four,meet⟩⟩
  have included : Original.fours s ⊆ F := fun _ hp => h.recover_four hp
  exact (card_le_card included).trans nine.le

end Stars15.Envelope
end
