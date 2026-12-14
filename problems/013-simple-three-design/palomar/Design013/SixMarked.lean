module

public import Design013.DisjointPair

@[expose] public section

open Finset
namespace Design16.FourthOrder.SixMarked

def bucket (F : Finset Points) (K : Points) (i : ℕ) : Finset Points :=
  F.filter fun B => (K ∩ B).card = i

def hit (S : Finset Points) (R : Points) : ℕ := (S.filter (R ⊆ ·)).card

def avoid (S : Finset Points) (x y : Fin 16) : Finset Points :=
  S.filter fun B => x ∉ B ∧ y ∉ B

abbrev n (F : Finset Points) (K : Points) (i : ℕ) (R : Points) :=
  hit (bucket F K i) R

theorem empty_hit (S : Finset Points) : hit S ∅ = S.card := by simp [hit]

theorem restrict_le (S : Finset Points) {R Q : Points} (h : R ⊆ Q) :
    hit S Q ≤ hit S R := by
  exact card_le_card (fun B hB => mem_filter.mpr
    ⟨(mem_filter.mp hB).1, h.trans (mem_filter.mp hB).2⟩)

theorem hit_le (S : Finset Points) (R : Points) : hit S R ≤ S.card :=
  card_le_card (filter_subset _ _)

theorem mono_family {S T : Finset Points} (h : S ⊆ T) (R : Points) :
    hit S R ≤ hit T R := card_le_card (filter_subset_filter _ h)

theorem split_xy (S : Finset Points) (x y : Fin 16) (R : Points) :
    hit S R + hit S (insert x (insert y R)) =
      hit S (insert x R) + hit S (insert y R) + hit (avoid S x y) R := by
  classical
  simp only [hit, avoid, filter_filter]
  simp_rw [card_filter, insert_subset_iff]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  by_cases a : x ∈ B <;> by_cases b : y ∈ B <;> by_cases c : R ⊆ B <;> simp [a,b,c]

theorem split_p (S : Finset Points) (p : Fin 16) (R : Points) :
    hit S R = hit S (insert p R) + hit (S.filter fun B => p ∉ B) R := by
  classical
  simp only [hit, filter_filter]
  simp_rw [card_filter, insert_subset_iff]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  by_cases a : p ∈ B <;> by_cases b : R ⊆ B <;> simp [a,b]

theorem singleton_hit (Z R : Points) :
    hit {Z} R = if R ⊆ Z then 1 else 0 := by
  classical
  by_cases h : R ⊆ Z <;> simp [hit, filter_singleton, h]

theorem triple_range (F : Finset Points) (K : Points) (x y z : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (joint : n F K 2 {x,y} = 12) :
    3 ≤ n F K 2 {x,y,z} ∧ n F K 2 {x,y,z} ≤ 5 := by
  classical
  have ft : hit F {x,y,z} = 5 := bal _ (by simp [xy,xz,yz])
  have fp : hit F {x,y} = 14 := by
    have h := lower F id sz bal ({x,y} : Points) (by simp [xy])
    simpa [hit, xy, multiplicity] using h
  let rest := F.filter fun B => (K ∩ B).card ≠ 2
  have partition (R : Points) : hit F R = n F K 2 R + hit rest R := by
    simp only [hit, n, bucket, rest, filter_filter]
    simp_rw [card_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro B _
    by_cases a : (K ∩ B).card = 2 <;> by_cases b : R ⊆ B <;> simp [a,b]
  have e₁ := partition {x,y}
  have e₂ := partition {x,y,z}
  have h := restrict_le rest (R := {x,y}) (Q := {x,y,z}) (by simp)
  omega

end Design16.FourthOrder.SixMarked
