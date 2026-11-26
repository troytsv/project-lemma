import L14.Covering
import Mathlib.Tactic

/-! Incidence and excess identities for arbitrary indexed covers with block capacity twelve. -/
namespace CoverForty.Incidence
open Finset
abbrev Point := Fin 40
abbrev Block := Fin 15
abbrev Blocks := Block → Finset Point

def row (B : Blocks) (x : Point) : Finset Block := univ.filter (fun i => x ∈ B i)
def rank (B : Blocks) (x : Point) : ℕ := (row B x).card
def hits (B : Blocks) (x y : Point) : ℕ := (row B x ∩ row B y).card
def excess (B : Blocks) (x y : Point) : ℕ := hits B x y - 1
def low (B : Blocks) : Finset Point := univ.filter (fun x => rank B x = 4)
def five (B : Blocks) : Finset Point := univ.filter (fun x => rank B x = 5)

theorem positive_hits {B : Blocks} (cover : L14.CoversPairs B) (x y : Point) :
    0 < hits B x y := by
  have own (a : Point) : ∃ i, a ∈ B i := by
    let b : Point := if a = 0 then 1 else 0
    have ne : a ≠ b := by by_cases h : a = 0 <;> simp [b,h]
    obtain ⟨i,h,_⟩ := cover a b ne
    exact ⟨i,h⟩
  apply card_pos.mpr
  by_cases h : x=y
  · subst y; obtain ⟨i,hi⟩ := own x; exact ⟨i,by simp [row,hi]⟩
  · obtain ⟨i,hx,hy⟩ := cover x y h; exact ⟨i,by simp [row,hx,hy]⟩

theorem sum_hits (B : Blocks) (x : Point) :
    ∑ y, hits B x y = ∑ i ∈ row B x, (B i).card := by
  have count (y : Point) : hits B x y = ∑ i ∈ row B x, if y ∈ B i then 1 else 0 := by
    rw [← sum_filter]
    have eq : (row B x).filter (fun i => y ∈ B i) = row B x ∩ row B y := by
      ext i; simp [row]
    simp [eq,hits]
  simp_rw [count]
  rw [sum_comm]
  apply sum_congr rfl; intro i _; simp

theorem total_rank (B : Blocks) : ∑ x, rank B x = ∑ i, (B i).card := by
  simp only [rank,row,card_filter]
  rw [sum_comm]
  simp

theorem row_budget {B : Blocks} (capacity : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (x : Point) :
    (∑ y ∈ univ.erase x, excess B x y) + 39 + rank B x ≤ 12 * rank B x := by
  have count (y : Point) : excess B x y + 1 = hits B x y :=
    Nat.sub_add_cancel (positive_hits cover x y)
  have split := sum_erase_add (s := (univ : Finset Point)) (f := hits B x) (mem_univ x)
  have cardE : (univ.erase x).card = 39 := by simp
  have whole := sum_hits B x
  have cap := sum_le_sum (s := row B x) (fun i _ => capacity i)
  simp only [sum_const,smul_eq_mul,rank] at cap ⊢
  rw [← split] at whole
  simp only [hits,inter_self] at whole
  have eq : ∑ y ∈ univ.erase x, hits B x y =
      (∑ y ∈ univ.erase x, excess B x y) + 39 := by
    simp only [← count, sum_add_distrib, sum_const, cardE, smul_eq_mul, mul_one]
  change (∑ y ∈ univ.erase x, hits B x y) + (row B x).card = _ at whole
  rw [eq] at whole
  omega

theorem min_rank {B : Blocks} (capacity : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (x : Point) : 4 ≤ rank B x := by
  have := row_budget capacity cover x
  omega

theorem population {B : Blocks} (capacity : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) :
    20 ≤ (low B).card ∧ 60 ≤ 2*(low B).card + (five B).card := by
  have each (x : Point) : 6 ≤ rank B x +
      (if x ∈ low B then 2 else 0) + (if x ∈ five B then 1 else 0) := by
    have := min_rank capacity cover x
    simp [low,five]; split <;> split <;> omega
  have lowEach (x : Point) : 5 ≤ rank B x + (if x ∈ low B then 1 else 0) := by
    have := min_rank capacity cover x
    simp [low]; split <;> omega
  have h₁ := sum_le_sum (s := (univ : Finset Point)) (fun x _ => each x)
  have h₂ := sum_le_sum (s := (univ : Finset Point)) (fun x _ => lowEach x)
  have total := sum_le_sum (s := (univ : Finset Block)) (fun i _ => capacity i)
  simp [sum_add_distrib, total_rank] at h₁ h₂ total
  omega

theorem multiplicity_le_two {B : Blocks} (capacity : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (x : Point) (hx : rank B x = 4) :
    (univ.filter (fun y => row B y = row B x)).card ≤ 2 := by
  let s := (univ.erase x).filter (fun y => row B y = row B x)
  have charge (y : Point) (hy : y ∈ s) : 3 = excess B x y := by
    have eq := (mem_filter.mp hy).2
    change (row B x).card = 4 at hx
    simp [excess,hits,eq,hx]
  have cost : s.card * 3 ≤ ∑ y ∈ univ.erase x, excess B x y := by
    calc
      s.card * 3 = ∑ _y ∈ s, 3 := by simp
      _ = ∑ y ∈ s, excess B x y := sum_congr rfl charge
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have bound := row_budget capacity cover x
  have eq : s = (univ.filter (fun y => row B y = row B x)).erase x := by
    ext y; simp [s,and_comm]
  have mem : x ∈ univ.filter (fun y => row B y = row B x) := by simp
  rw [eq,card_erase_of_mem mem] at cost
  omega

#print axioms population
#print axioms multiplicity_le_two
end CoverForty.Incidence
