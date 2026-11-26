import SevenBound

/-! Balanced replication exchanges in the actual forty-point covering. -/
namespace CoverForty.LowTrade
open Finset Incidence ElevenCore

/-- Replace the membership rows of the donor points by those of the chosen recipients. -/
def replaceRows (B : Blocks) (P : Finset Point) (f : Point → Point) : Blocks :=
  fun i => (B i \ P) ∪ P.filter (fun x => f x ∈ B i)

theorem row_replace (B : Blocks) (P : Finset Point) (f : Point → Point) (x : Point) :
    row (replaceRows B P f) x = row B (if x ∈ P then f x else x) := by
  ext i
  by_cases h : x ∈ P <;> simp [row,replaceRows,h]

theorem cover_replace {B : Blocks} (cov : L14.CoversPairs B) (P : Finset Point) (f : Point → Point) :
    L14.CoversPairs (replaceRows B P f) := by
  intro x y _
  let g (x : Point) := if x ∈ P then f x else x
  obtain ⟨i,hit⟩ := card_pos.mp (positive_hits cov (g x) (g y))
  have xy : i ∈ row (replaceRows B P f) x ∩ row (replaceRows B P f) y := by
    rw [row_replace,row_replace]
    exact hit
  exact ⟨i,(mem_filter.mp (mem_inter.mp xy).1).2,(mem_filter.mp (mem_inter.mp xy).2).2⟩

def balanced (B : Blocks) (P : Finset Point) (f : Point → Point) :=
  ∀ i, (P.filter (fun x => f x ∈ B i)).card = (B i ∩ P).card

theorem sizes_replace {B : Blocks} {P : Finset Point} {f : Point → Point} (counts : balanced B P f)
    (i : Block) : (replaceRows B P f i).card = (B i).card := by
  have dis : Disjoint (B i \ P) (P.filter (fun x => f x ∈ B i)) := by
    exact disjoint_left.mpr (fun _ x y => (mem_sdiff.mp x).2 (mem_filter.mp y).1)
  rw [replaceRows,card_union_of_disjoint dis,counts]
  exact card_sdiff_add_card_inter ..

/-- Moving singleton donor points to distinct, previously singleton rank-four
recipients increases the number of doubled types by at least the donor count.
Every input block size is preserved by the coordinatewise balance hypothesis. -/
theorem count_gain {B : Blocks} {P : Finset Point} {f : Point → Point}
    (donors : ∀ x ∈ P, ∀ y, row B y = row B x → y = x)
    (outside : ∀ x ∈ P, f x ∉ P) (rank4 : ∀ x ∈ P, rank B (f x) = 4)
    (fresh : ∀ x ∈ P, row B (f x) ∉ doubledTypes B)
    (distinct : Set.InjOn (fun x => row B (f x)) P) :
    (doubledTypes B).card + P.card ≤ (doubledTypes (replaceRows B P f)).card := by
  classical
  let new := P.image (fun x => row B (f x))
  have kept : doubledTypes B ⊆ doubledTypes (replaceRows B P f) := by
    intro T ht
    obtain ⟨four,x,y,ne,rx,ry⟩ := mem_doubledTypes.mp ht
    have xn : x ∉ P := fun xp => ne (donors x xp y (ry.trans rx.symm)).symm
    have yn : y ∉ P := fun yp => ne (donors y yp x (rx.trans ry.symm))
    exact mem_doubledTypes.mpr ⟨four,x,y,ne,by simpa only [row_replace,ite_eq_right xn] using rx,
      by simpa only [row_replace,ite_eq_right yn] using ry⟩
  have newly : new ⊆ doubledTypes (replaceRows B P f) := by
    intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have ne : x ≠ f x := fun e => outside x hx (e ▸ hx)
    exact mem_doubledTypes.mpr ⟨rank4 x hx,x,f x,ne,by rw [row_replace,ite_eq_left hx],
      by rw [row_replace,ite_eq_right (outside x hx)]⟩
  have dis : Disjoint (doubledTypes B) new := by
    apply disjoint_left.mpr
    intro T old mem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    exact fresh x hx old
  have gain := card_le_card (union_subset kept newly)
  rw [card_union_of_disjoint dis,show new.card = P.card from card_image_of_injOn distinct] at gain
  exact gain

/-- The six-type global bound rules out a balanced trade with more recipients
than the remaining duplication allowance, even in an undersized cover. -/
theorem trade_budget {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    {P : Finset Point} {f : Point → Point} (counts : balanced B P f)
    (donors : ∀ x ∈ P, ∀ y, row B y = row B x → y = x) (outside : ∀ x ∈ P, f x ∉ P)
    (rank4 : ∀ x ∈ P, rank B (f x) = 4) (fresh : ∀ x ∈ P, row B (f x) ∉ doubledTypes B)
    (distinct : Set.InjOn (fun x => row B (f x)) P) :
    (doubledTypes B).card + P.card ≤ 6 :=
  (count_gain donors outside rank4 fresh distinct).trans
    (CoreExtend.doubled_types_le_six (fun i => (sizes_replace counts i).trans_le (cap i))
      (cover_replace cov P f))

#print axioms trade_budget

/-- If any full covering exists, one exists that admits no nonempty balanced
exchange from singleton donors to distinct fresh rank-four recipients. -/
theorem exists_trade_free {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) :
    ∃ D : Blocks, (∀ i, (D i).card = 12) ∧ L14.CoversPairs D ∧
      ∀ (P : Finset Point) (f : Point → Point), balanced D P f →
        (∀ x ∈ P, ∀ y, row D y = row D x → y = x) → (∀ x ∈ P, f x ∉ P) →
        (∀ x ∈ P, rank D (f x) = 4) → (∀ x ∈ P, row D (f x) ∉ doubledTypes D) →
        Set.InjOn (fun x => row D (f x)) P → P = ∅ := by
  classical
  let sizes := (range 7).filter fun n => ∃ C : Blocks, (∀ i, (C i).card = 12) ∧
    L14.CoversPairs C ∧ (doubledTypes C).card = n
  have occurs (C : Blocks) (fc : ∀ i, (C i).card = 12) (cc : L14.CoversPairs C) :
      (doubledTypes C).card ∈ sizes := by
    have bound := CoreExtend.doubled_types_le_six (fun i => (fc i).le) cc
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),C,fc,cc,rfl⟩
  have ne : sizes.Nonempty := ⟨_,occurs B full cov⟩
  obtain ⟨D,filled,covered,eq⟩ := (mem_filter.mp (max'_mem sizes ne)).2
  refine ⟨D,filled,covered,?_⟩
  intro P f counts single outside four fresh different
  have good := occurs (replaceRows D P f) (fun i => (sizes_replace counts i).trans (filled i))
    (cover_replace covered P f)
  have gain := (count_gain single outside four fresh different).trans (le_max' sizes _ good)
  exact card_eq_zero.mp (by omega)

#print axioms exists_trade_free
end CoverForty.LowTrade
