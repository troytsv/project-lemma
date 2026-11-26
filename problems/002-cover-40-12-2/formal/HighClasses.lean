import RankFive

/-! The rank-five type quotient at the twenty-low population. -/
namespace CoverForty.Incidence
open Finset

def highTypes (B : Blocks) := (five B).image (row B)
def copies (B : Blocks) (T : Finset Block) := ((five B).filter (fun y => row B y = T)).card
def rowExcess (S T : Finset Block) := (S ∩ T).card - 1

theorem twenty_partition {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) :
    (five B).card = 20 ∧ Disjoint (low B) (five B) ∧ low B ∪ five B = univ := by
  have dis : Disjoint (low B) (five B) := by
    apply disjoint_left.mpr
    intro x hx hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have pop := (population cap cov).2
  have k := card_union_of_disjoint dis
  have upper := card_le_card (subset_univ (low B ∪ five B))
  have u : (univ : Finset Point).card = 40 := by decide
  rw [u] at upper
  exact ⟨by omega,dis,eq_of_subset_of_card_le (subset_univ _) (by omega)⟩

theorem class_sum {M : Type*} [AddCommMonoid M] (B : Blocks) (f : Finset Block → M) :
    ∑ T ∈ highTypes B, copies B T • f T = ∑ x ∈ five B, f (row B x) := by
  have h := sum_fiberwise_of_maps_to' (s := five B) (t := highTypes B) (g := row B)
    (fun x hx => mem_image_of_mem _ hx) f
  simpa only [sum_const,copies] using h

theorem high_partition_mass (B : Blocks) : ∑ T ∈ highTypes B, copies B T = (five B).card := by
  simpa using class_sum B (fun _ => (1:ℕ))

theorem class_bounds {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {T : Finset Block} (hT : T ∈ highTypes B) :
    T.card = 5 ∧ 1 ≤ copies B T ∧ copies B T ≤ 5 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
  have rx := (mem_filter.mp hx).2
  have fx : x ∈ (five B).filter (fun y => row B y = row B x) := by simp [hx]
  have size := card_erase_add_one fx
  have same : ((five B).filter (fun y => row B y = row B x)).erase x =
      ((five B).erase x).filter (fun y => row B y = row B x) := by
    ext y
    simp [and_assoc]
  rw [same] at size
  have bound := five_other_copies cap cov rx (five B)
  unfold copies
  exact ⟨rx,by omega,by omega⟩

/-- The quotient keeps the complete physical multiplicities, including the self term. -/
theorem class_budget {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) (x : Point) :
    (∑ y ∈ low B, excess B x y) +
      (∑ T ∈ highTypes B, copies B T * rowExcess (row B x) T) + 40 = 12 * rank B x := by
  obtain ⟨_,dis,parts⟩ := twenty_partition (fun i => (full i).le) cov n
  have budget := sum_hits B x
  rw [sum_congr rfl (fun i _ => full i)] at budget
  have h (y : Point) : hits B x y = excess B x y + 1 :=
    (Nat.sub_add_cancel (positive_hits cov x y)).symm
  simp_rw [h] at budget
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,
    Fintype.card_fin] at budget
  have sum := class_sum B (fun T => rowExcess (row B x) T)
  simp only [nsmul_eq_mul,Nat.cast_id] at sum
  rw [sum]
  change (∑ y ∈ low B, excess B x y) + (∑ y ∈ five B, excess B x y) + 40 = _
  rw [← sum_union dis,parts]
  change _ = 12 * (row B x).card
  omega

/-- Every physical copy of a five-row incurs the same low-point charge. -/
theorem mixed_class_cost {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {x : Point} (hx : x ∈ low B) (T : Finset Block) :
    copies B T * rowExcess (row B x) T ≤ 5 := by
  let F := (five B).filter (fun y => row B y = T)
  have sub : F ⊆ univ.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro eq
    subst y
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp (mem_filter.mp hy).1).2
    omega
  have eq : copies B T * rowExcess (row B x) T = ∑ y ∈ F, excess B x y := calc
    _ = ∑ _ ∈ F, rowExcess (row B x) T := by simp [F,copies]
    _ = _ := by
      apply sum_congr rfl
      intro y hy
      simp only [rowExcess,excess,hits,(mem_filter.mp hy).2]
  have le := sum_le_sum_of_subset (f := excess B x) sub
  have budget := row_budget cap cov x
  have rx := (mem_filter.mp hx).2
  omega

/-- The self-class uses four units per copy; every different class consumes
its physical multiplicity times the excess between the two row supports. -/
theorem high_residual_budget {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20)
    {T : Finset Block} (ht : T ∈ highTypes B) :
    (∑ y ∈ low B, rowExcess T (row B y)) +
      (∑ S ∈ (highTypes B).erase T, copies B S * rowExcess T S) + 4 * copies B T = 20 := by
  obtain ⟨x,hx,eq⟩ := mem_image.mp ht
  have rx := (mem_filter.mp hx).2
  have cardT := (class_bounds (fun i => (full i).le) cov ht).1
  have budget := class_budget full cov n x
  change (∑ y ∈ low B, rowExcess (row B x) (row B y)) + _ + 40 = _ at budget
  rw [rx,eq,← sum_erase_add (highTypes B) _ ht] at budget
  have diag : rowExcess T T = 4 := by simp [rowExcess,cardT]
  rw [diag] at budget
  omega

theorem other_class_cost {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20)
    {T S : Finset Block} (ht : T ∈ highTypes B) (hs : S ∈ highTypes B) (ne : S ≠ T) :
    copies B S * rowExcess T S + 4 * copies B T ≤ 20 := by
  have bound := high_residual_budget full cov n ht
  have term := single_le_sum (f := fun A => copies B A * rowExcess T A)
    (fun A _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,hs⟩)
  omega

/-- Every point outside a fivefold high class meets its support exactly once. -/
theorem saturated_unit_hit {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20)
    {T : Finset Block} (ht : T ∈ highTypes B) (sat : copies B T = 5)
    {y : Point} (outside : row B y ≠ T) : (T ∩ row B y).card = 1 := by
  obtain ⟨x,_,eq⟩ := mem_image.mp ht
  have pos := positive_hits cov x y
  change 0 < (row B x ∩ row B y).card at pos
  rw [eq] at pos
  suffices h : rowExcess T (row B y) = 0 by unfold rowExcess at h; omega
  obtain ⟨_,_,cover⟩ := twenty_partition (fun i => (full i).le) cov n
  have hyp := high_residual_budget full cov n ht
  rw [sat] at hyp
  have inside : y ∈ low B ∪ five B := cover ▸ mem_univ _
  rcases mem_union.mp inside with hl | hh
  · have term := single_le_sum (f := fun z => rowExcess T (row B z))
      (fun z _ => Nat.zero_le _) hl
    omega
  · have other : row B y ∈ highTypes B := mem_image_of_mem _ hh
    have bound := other_class_cost full cov n ht other outside
    have nonzero := (class_bounds (fun i => (full i).le) cov other).2.1
    rw [sat] at bound
    have zero : copies B (row B y) * rowExcess T (row B y) = 0 := by omega
    rcases Nat.mul_eq_zero.mp zero with zero | zero <;> omega

#print axioms saturated_unit_hit
#print axioms class_budget
#print axioms mixed_class_cost
end CoverForty.Incidence
