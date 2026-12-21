import Threshold78

open Finset
namespace Stars15.Small

open Envelope Envelope.Original

/-- At the threshold the ninth row still meets all types, regardless of
    whether it belongs to the support. -/
theorem exact_grid (s : Family) (w : Edge → ℝ) (k : ℝ)
    (cp : 0 < k) (pos : ∀ p ∈ s, 0 < w p)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (cap : ∀ i, load s w i ≤ k) (large : 77*k ≤ 23 * ∑ p ∈ s, w p) :
    ∃ G : Family, G.card = 9 ∧
      (∀ p ∈ G, ∀ q ∈ G, p ≠ q → (p ∩ q).card = 1) ∧
      (active G).card = 12 ∧ (∀ i ∈ active G, deg G i = 3) ∧
      ∀ p : Edge, p ∈ G ↔ p.card = 4 ∧ ∀ q ∈ s, (p ∩ q).Nonempty := by
  obtain ⟨F,G,f,_,fc,add,gc,four,lin,act,deg3,cl⟩ :=
    shape s w k cp (fun p hp => (pos p hp).le) (fun p hp _ q hq _ => hi p hp q hq) cap
      (by linarith)
  have sub : fours s ⊆ G := by
    intro p hp
    obtain ⟨ps,c⟩ := mem_filter.mp hp
    exact cl p c (fun q hq _ => hi p ps q hq)
  have fg : F ⊆ G := by rw [add];exact subset_insert _ _
  have ff : F ⊆ fours s := fun p hp => mem_filter.mpr ⟨f hp,four p (fg hp)⟩
  refine ⟨G,gc,lin,act,deg3,?_⟩
  intro p
  refine ⟨fun pg => ⟨four p pg,?_⟩,fun a => cl p a.1 (fun q hq _ => a.2 q hq)⟩
  intro q qs
  by_contra miss
  have ps : p ∉ s := fun h => miss (hi p h q qs)
  have a : fours s ⊆ G.erase p := fun r hr =>
    mem_erase.mpr ⟨fun e => ps (e ▸ (mem_filter.mp hr).1), sub hr⟩
  have b := card_le_card ff
  have n : (G.erase p).card = 8 := by rw [card_erase_of_mem pg,gc]
  have eq := eq_of_subset_of_card_le a (by omega)
  have tight := (at_eight s w k cp pos hi cap large (by rw [eq,n])).2
  have one (r : Edge) (hr : r ∈ G.erase p) : (q ∩ r).card = 1 := by
    have rf : r ∈ fours s := by rwa [eq]
    rw [inter_comm]
    apply (tight r rf).2 q qs
    intro e
    apply miss
    rw [e]
    exact card_pos.mp (by rw [lin p pg r (sub rf) (mem_erase.mp hr).1.symm];decide)
  have three (i : Site) (_ : i ∈ q) : deg G i = if i ∈ active G then 3 else 0 := by
    split
    · next ha => exact deg3 _ ha
    · next ha => exact Nat.eq_zero_of_not_pos (fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩))
  have total := Inverse.incidences_one G q
  rw [← add_sum_erase G _ pg,inter_comm q p,not_nonempty_iff_eq_empty.mp miss,
    card_empty,zero_add,sum_congr rfl one,sum_const,smul_eq_mul,n,
    sum_congr rfl three,← sum_filter,sum_const,smul_eq_mul] at total
  omega

end Stars15.Small
